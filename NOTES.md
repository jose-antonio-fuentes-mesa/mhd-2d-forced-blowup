# Notes for the reader who wants to go inside the proof

`README.md` contains the statements, the map to the paper and the differences with its text. These notes
explain the vocabulary of the code, folder by folder.

## Functions
* `SF E 𝕜`: the commutative algebra of `C^∞` functions `E → 𝕜`; `SF.D v` is the derivation in the direction `v`.
  `Pt n = Fin n → ℝ`, `SF.pd i` is a partial derivative, `SF.pdw w` the composition of those in the word `w`.
* `(t, x₁, x₂)` is a point of `Pt 3` (`SF3 𝕜 = SF (Pt 3) 𝕜`), and `(t, z₁, z₂, θ)` a point of `Pt 4`
  (`Prof = SF (Pt 4) ℂ`, the profiles). The time is always the coordinate number `0`.
* The profiles are complex valued; the layer is real, and the real part is taken at the end.

## Parameters and bounds (`Mhd/Param`)
* `Config k`: a pump together with the parameters and the data of Lemma 4.1. `ev k`: the filter "eventually" on
  configurations. The integers `qq k`, `R₁ k`, `R₂ k`, `JJ k` are `q, R₁, R₂, J`; the powers `C.Λ, C.lam, C.ν, C.Γ,
  C.μ, C.r` are `Λ, λ, ν, Γ, μ, r`. They are irreducible, so that Lean never unfolds a power such as `Λ^200`.
  `C.k0` is `κ₀`, and `C.hr` is `h = μκ₀`.
* `Frame k n`: a region for each configuration, and the cost of each derivative. `IsO 𝓕 F δ`: `F = O(δ)` in the region,
  with all its derivatives. `Wt a ς` is the weight `Λ^a ς`, and `one1 = 1`.
* Frames: `fr4 J s` (profiles, `t ∈ J`, `∂ₜ` costs `Λ^s`), `F2 = fr4 J2 150` (second stage), `fr3 J c` (functions of
  `(t, x)`), `frU c` (all the points), `frB c` (the core of the pump).
* Closure lemmas have the names `IsO.add`, `IsO.coef_mul`, `IsO.pdz`, `IsO.dd`, `IsO.lp`, `IsO.tr`, `IsO.brk`, `IsO.NS`, …

## Geometry (`Mhd/Background`, `Mhd/Phase`)
* `C.Ψ`, `C.psii` (`Ψ⁻¹`), `C.kap`, `C.vh` (`v̂`), `C.YY a` (`Y_a`), `C.ee a` (`e_a`), `C.Ia = (t_a, t_b)`.
* `C.dd a` (`d_a`), `C.lp` (`𝓛`), `C.tr` (`𝓣`), `C.brk` (`[·,·]`), `C.sh F` (`F^♯`), `C.av` (`𝖬`), `C.In` (`𝖨`).
* `C.Bo Z = C.NS Z + C.Sl (C.nav Z)` is `𝓑Z = 𝓑_osc Z + 𝓢[ν²𝖬Z]`; `C.Ef`, `C.Es` are the errors `E_f`, `E_s`.

## The stages
* `Stage1 n A0 A Z`: the conclusions of Proposition 6.6. `Stage2 n' A Z I Aw Zw`: those of Proposition 8.7.
* A family `(F_{jℓ})` is an element of `Fm = AddMonoidAlgebra Prof (ℕ × ℤ)`; `X.co (j, ℓ)` is a component, `Fm.io F` the
  family with the only component `F` at `(0, 0)`. `C.dl ℓ a`, `C.lpl ℓ`, `C.Bl ℓ` are `d_a^ℓ`, `𝓛^ℓ`, `𝓑^ℓ`; `C.Dd`, `C.BrF`,
  `C.LF`, `C.Tr`, `C.BF` act on families, and `C.Ev w` is the evaluation `∑ F_{jℓ} w^j e^{iℓϑ}`.
* `Jo κ μ` is the Jost solution, `kap0 μ` is `κ₀`, `gam μ`, `vpi μ` are `γ`, `ϖ`, and `sig μ` is `ς`.

## The end of the proof (`Mhd/Final`)
* `LayerData`: the output of both stages. `D.Phi`, `D.AA`, `D.Er` are `Φ`, `𝐀`, `E`; `D.phi1`, `D.psi1` are (9.1); `D.vc`,
  `D.phi2` are the correction (9.5) and `φ̃⁽²⁾`; `Mol ε R` is the mollifier; `D.phif`, `D.psif` are (9.10).
* `FS J a b F`: `F` is the sum of a fast part `O(Λ^a)`, whose derivatives cost `λ`, and of a slow part `O(Λ^b)`, whose
  derivatives cost `Λ^185`. `FSJ` is the same on the three intervals of time that cover the life of the layer.

## Checks (`Mhd/Audit`)
* `Checks.lean`: the definitions of `Mhd/Defs.lean` mean what they should; no solution exists after the time `T`.
* `LiteralDefs.lean`, `Literal.lean`: a second formulation of both theorems on the quotient torus, and its proof.

## Practical remarks
* The notation `ω` (scope `ContDiff`) is a token: it cannot be a variable name.
* Never let Lean see a numeral power such as `C.Λ ^ 182` in `positivity`, `gcongr` or `field_simp`: use `C.pw 182`.
* If the kernel complains of a deep recursion, some term contains a beta-redex and definitions are being unfolded: state
  the general fact for variables, and apply it.
* Memory: every module imports all of Mathlib, which is about 4 GB of files mapped in memory; all the jobs share them,
  and each job adds less than 0.5 GB of its own. With 8 GB the library is built with two jobs at a time.
