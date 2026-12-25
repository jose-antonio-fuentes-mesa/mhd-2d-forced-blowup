#!/usr/bin/env bash
set -euo pipefail

# Re-check the complete proof with two kernels that are independent of Lean's own one, and compare the theorems
# with the text of the statements in Mhd/Defs.lean, Mhd/MainTheorem.lean and Mhd/Audit/LiteralDefs.lean, compiled
# separately with Mathlib only. Run `lake build` first.
# The programs leanexport, con-leche and nanoda_bin come with the Lean toolchain. The exported files (about 0.8 GB)
# are written in .lake/export; with two cores it takes about 4 minutes, and 8 GB of memory are enough.
#
# Usage: ./scripts/kernels.sh

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR/.."
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
export PATH="$(lake env printenv LEAN_SYSROOT)/bin:$PATH"
OUT="$PWD/.lake/export"
mkdir -p "$OUT/olean"
THEOREMS=(MHD.mhd_blowup MHD.mhd_blowup_data MHD.Literal.theorem_1_1 MHD.Literal.theorem_1_2)

echo "==> [1/4] Compiling the statements alone, with Mathlib only..."
# con-leche needs files with the definitions and the statements, in which every proof is replaced by `sorry`.
# They are written in .lake/export from the text of the library, and they are not part of it.
python3 - "$OUT" <<'PYEOF'
import pathlib, re, sys
out = pathlib.Path(sys.argv[1])
defs, main, lit = (pathlib.Path("Mhd", f).read_text(encoding="utf-8") for f in ("Defs.lean", "MainTheorem.lean", "Audit/LiteralDefs.lean"))
statements = re.findall(r"^theorem .*?:= by\n", main, flags=re.S | re.M)
assert [t.split()[1] for t in statements] == ["mhd_blowup", "mhd_blowup_data"]
(out / "Challenge.lean").write_text(defs[defs.index("import Mathlib"):defs.rindex("end MHD")]
    + "\n".join(t + "  sorry\n" for t in statements) + "\nend MHD\n", encoding="utf-8")
(out / "ChallengeLiteral.lean").write_text(lit[lit.index("import Mathlib"):lit.rindex("end MHD.Literal")]
    + "\n".join(f"theorem theorem_1_{i} : Theorem_1_{i} := by\n  sorry\n" for i in (1, 2)) + "\nend MHD.Literal\n", encoding="utf-8")
PYEOF
LP="$(lake env printenv LEAN_PATH)"
compile() {
  LEAN_PATH="$LP" lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false -o "$OUT/olean/$1.olean" "$OUT/$1.lean" > /dev/null
}
compile Challenge & P1=$!
compile ChallengeLiteral & P2=$!
wait "$P1"; wait "$P2"

echo "==> [2/4] Exporting the statements, and the proofs with everything that they use from Mathlib and TauCeti..."
LEAN_PATH="$OUT/olean:$LP" leanexport Challenge ChallengeLiteral -- "${THEOREMS[@]}" > "$OUT/challenge.ndjson" & P1=$!
LEAN_PATH="$LP" leanexport Mhd.Audit.Literal -- "${THEOREMS[@]}" > "$OUT/solution.ndjson" & P2=$!
wait "$P1"; wait "$P2"

echo "==> [3/4] con-leche: checking the proofs, and comparing the theorems with the statements..."
con-leche --compare "$OUT/challenge.ndjson" "$OUT/solution.ndjson" > "$OUT/con-leche.log" 2>&1 || { cat "$OUT/con-leche.log"; exit 1; }
sed -n '/accepted\|justified\|invalid\|rejected\|error/s/^/    /p' "$OUT/con-leche.log"
if [ "$(grep -c '^con-leche: theorem .* justified by the solution' "$OUT/con-leche.log")" -ne "${#THEOREMS[@]}" ]; then
  echo "Error: con-leche did not justify the ${#THEOREMS[@]} theorems."
  exit 1
fi

echo "==> [4/4] nanoda: checking the proofs; only the three standard axioms are permitted..."
cat > "$OUT/nanoda.json" <<JSON
{"export_file_path":"$OUT/solution.ndjson","use_stdin":false,"num_threads":4,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_declars":[],"pp_to_stdout":true,"print_axioms":true,"print_success_message":true}
JSON
nanoda_bin "$OUT/nanoda.json" | sed '/^$/d; s/^/    /'
echo "Both kernels accept the proofs."
