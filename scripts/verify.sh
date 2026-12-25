#!/usr/bin/env bash
set -euo pipefail

# Build and verify the Lean 4 formalization of
# "Finite-time blow-up for the two-dimensional ideal MHD equations with smooth forcing".
#
# Usage:
#   ./scripts/verify.sh              # Build the library with `lake build`, and audit it
#   ./scripts/verify.sh --audit-only # Skip the build: only the audit of the compiled library
#   ./scripts/verify.sh --rebuild    # Delete the compiled files of this project, and build it from scratch

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

AUDIT_ONLY=0
FORCE_REBUILD=0
while [ $# -gt 0 ]; do
  case "$1" in
    --audit-only) AUDIT_ONLY=1; shift ;;
    --rebuild)    FORCE_REBUILD=1; shift ;;
    -h|--help)    sed -n '4,10p' "$0"; exit 0 ;;
    *)            echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done

command -v lake >/dev/null 2>&1 || { echo "Error: lake not found on PATH (install elan first)." >&2; exit 1; }
command -v python3 >/dev/null 2>&1 || { echo "Error: python3 not found on PATH." >&2; exit 1; }

if [ "$AUDIT_ONLY" -eq 0 ]; then
  echo "==> [1/4] Building the library with 'lake build'..."
  if [ "$FORCE_REBUILD" -eq 1 ]; then rm -rf .lake/build; fi
  mkdir -p .lake
  lake build 2>&1 | tee .lake/build.log
  echo "    Warnings and messages about the files of this library: $(grep -cE '^(warning|info): Mhd' .lake/build.log || true)"
fi

echo "==> [2/4] Scanning all the .lean files of the repository for forbidden constructs..."
python3 - <<'PYEOF'
import pathlib, re, sys

root = pathlib.Path.cwd()
files = sorted(f for f in root.rglob("*.lean") if ".lake" not in f.relative_to(root).parts)
# besides the obvious ones, everything that could change the meaning of a statement or bypass the kernel
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "opaque", "extern", "implemented_by", "csimp",
             "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "infix", "infixl", "infixr", "prefix",
             "postfix", "initialize", "run_cmd", "run_elab", "run_meta", "set_option", "skipKernelTC", "ofReduceBool", "trustCompiler",
             "sorryAx", "lcProof", "proof_wanted", "partial", "stop", "#exit", "#eval", "exact?", "apply?"]

def strip_comments(s):
    out, i, n, depth, in_str = [], 0, len(s), 0, False
    while i < n:
        if depth == 0 and not in_str and s[i:i+2] == "--":
            while i < n and s[i] != "\n":
                i += 1
        elif not in_str and s[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and s[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            if s[i] == '"' and (i == 0 or s[i-1] != "\\"):
                in_str = not in_str
            out.append(s[i])
            i += 1
        else:
            if s[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

bad, thms, total = [], 0, 0
pat = re.compile(r"(?<![\w.'])(" + "|".join(map(re.escape, FORBIDDEN)) + r")(?![\w'])")
for f in files:
    text = f.read_text(encoding="utf-8")
    total += len(text.splitlines())
    code = strip_comments(text)
    thms += len(re.findall(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code))
    for idx, line in enumerate(code.splitlines(), 1):
        for mo in pat.finditer(line):
            bad.append((f.relative_to(root), idx, mo.group(1), line.strip()))
print(f"    Scanned {len(files)} files, {total} lines ({thms} theorem/lemma declarations): {len(bad)} forbidden constructs.")
for f, idx, kind, line in bad:
    print(f"    FORBIDDEN ({kind}) at {f}:{idx}: {line}", file=sys.stderr)
sys.exit(1 if bad else 0)
PYEOF

echo "==> [3/4] Asking Lean for the axioms used by every declaration of the compiled library..."
lake env lean --stdin <<'EOF2' 2>&1 | grep -v "module system" | sed '/^$/d; s/^\(.*info: \)\{0,1\}/    /'
import Mhd
open Lean
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut (nmod, ndecl, nthm) := (0, 0, 0)
  let mut bad : Array Name := #[]
  let mut todo : Array Name := #[]
  for i in [0:mods.size] do
    if mods[i]!.getRoot == `Mhd then
      nmod := nmod + 1
      for ci in env.header.moduleData[i]!.constants do
        ndecl := ndecl + 1
        if ci matches .thmInfo _ then nthm := nthm + 1
        if ci matches .axiomInfo _ | .opaqueInfo _ | .quotInfo _ then bad := bad.push ci.name
        if (Compiler.getImplementedBy? env ci.name).isSome || isExtern env ci.name then bad := bad.push ci.name
        if ci.isUnsafe || ci.isPartial then
          -- for its compiler, Lean adds a copy `f._unsafe_rec` of some recursive functions `f`; no proof can use it
          unless ci.name.getString! == "_unsafe_rec" do bad := bad.push ci.name
        else todo := todo.push ci.name
  -- everything that the declarations use, down to the core of Lean, following the types and the proofs
  let mut seen : NameSet := {}
  let mut (used, axs) := (0, (#[] : Array Name))
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    used := used + 1
    let some ci := env.find? c | throwError "unknown constant {c}"
    if ci matches .axiomInfo _ then axs := axs.push c
    if ci.isUnsafe || ci.isPartial then bad := bad.push c
    let mut ds := ci.type.getUsedConstants
    match ci with
    | .defnInfo v => ds := ds ++ v.value.getUsedConstants
    | .thmInfo v => ds := ds ++ v.value.getUsedConstants
    | .opaqueInfo v => ds := ds ++ v.value.getUsedConstants
    | .inductInfo v => ds := ds ++ v.ctors.toArray
    | _ => pure ()
    for d in ds do
      unless seen.contains d do todo := todo.push d
  unless bad.isEmpty do throwError "axioms, opaque or unsafe declarations in the library: {bad}"
  unless axs.all ([`propext, `Classical.choice, `Quot.sound].contains ·) do throwError "unexpected axioms: {axs}"
  logInfo s!"{nmod} modules with {ndecl} declarations, {nthm} of them theorems (some are generated by Lean): 0 axioms."
  logInfo s!"They use {used} declarations of the library, Mathlib, TauCeti and Lean, and only these axioms: {axs.toList}."
EOF2

echo "==> [4/4] Axioms used by the main theorems, according to Lean..."
AXIOM_OUT="$(
  lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false --stdin <<'EOF2' 2>&1 | grep -v "module system"
import Mhd
#print axioms MHD.mhd_blowup
#print axioms MHD.mhd_blowup_data
#print axioms MHD.Literal.theorem_1_1
#print axioms MHD.Literal.theorem_1_2
#print axioms MHD.Checks.no_continuation
EOF2
)"
echo "$AXIOM_OUT" | sed 's/^/    /'
if [ "$(echo "$AXIOM_OUT" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")" -ne 5 ]; then
  echo "ERROR: unexpected axioms." >&2
  exit 1
fi
echo "All checks passed."
