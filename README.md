# Finite-time blow-up for the 2D ideal MHD equations with smooth forcing

This repository contains the paper *Finite-time blow-up for the two-dimensional ideal magnetohydrodynamic equations with smooth forcing* ([PDF](MHD_2D_Forced_Blowup.pdf)) and a complete formalization in Lean 4 of its two theorems.

---

## The Result

The ideal incompressible magnetohydrodynamic (MHD) equations on the torus $\mathbb{T}^2=(\mathbb{R}/2\pi\mathbb{Z})^2$ are

```math
\partial_t u+u\cdot\nabla u+\nabla p=B\cdot\nabla B+f,\qquad
\partial_t B+u\cdot\nabla B=B\cdot\nabla u+g,\qquad
\mathrm{div}\,u=\mathrm{div}\,B=0,
```

where $u$ is the velocity of the fluid, $B$ is the magnetic field, $p$ is the pressure, and $f,g$ are given external forces. The vorticity is $\omega=\partial_1u_2-\partial_2u_1$ and the electric current is $j=\partial_1B_2-\partial_2B_1$.

**Theorem 1.1.** There exist $T\in(0,2]$ and vector fields $f,g\in C^\infty([0,T]\times\mathbb{T}^2;\mathbb{R}^2)$, divergence free and with zero mean, such that the solution with initial data $u(0)=B(0)=0$ exists, is unique and is $C^\infty$ on $[0,T)\times\mathbb{T}^2$, and satisfies

```math
\lim_{t\uparrow T}\Vert\omega(t)\Vert_{L^\infty}=\lim_{t\uparrow T}\Vert j(t)\Vert_{L^\infty}=+\infty .
```

Moreover, $u$ and $B$ stay bounded in $C^\alpha$ for $t\lt T$, for every $\alpha\in(0,1)$.

**Theorem 1.2.** For all divergence-free initial data $u_0,B_0\in C^\infty(\mathbb{T}^2;\mathbb{R}^2)$ there are $T\in(0,2]$ and divergence-free forces $f,g\in C^\infty([0,T]\times\mathbb{T}^2;\mathbb{R}^2)$ such that the solution with these data has the same properties. If $u_0$ has zero mean, so does $f$; if $B_0$ has zero mean, so does $g$.

The forces are smooth in space and time *up to and including* the time $T$ at which the solution becomes singular. Uniqueness is meant among $C^1$ solutions, on $[0,T')$ for every $T'\le T$.

### How the singularity is built

The solution is a cascade of layers which concentrate at the origin, at scales $L_n^{-1}\to0$. The flow constructed so far acts as a *pump*: near the origin it has no magnetic field, its vorticity is constant, and it rotates along elongated ellipses. It amplifies the next layer, which is born with an amplitude smaller than any prescribed power of its scale, and which becomes the next pump after three phases:

1. **Magneto-elliptic amplification.** Weak pulses of a uniform magnetic field, synchronised with the rotation of the pump, exchange the magnetic and the kinetic part of the layer, whose amplitude is multiplied in each half turn.
2. **Collision of Alfvén packets.** The last pulse, with half the area of the others, splits the packets of magnetic field in halves that travel in opposite directions. When they overlap, the magnetic field cancels *exactly* in a region and leaves there a shear flow with a prescribed profile.
3. **Nearly marginal Kelvin–Helmholtz instability.** A wave whose wavenumber is just below the critical one turns the shear flow into a much smaller and much faster elliptic vortex, which is the new pump.

The forces introduce the seed of each layer, create the pulses, and absorb the terms that do not cancel. Their part in step $n$ is bounded by $L_n^{-1}$ together with its derivatives of order at most $k_n$, with $k_n\to\infty$, and this is why they are $C^\infty$ up to $t=T$. A single step of the cascade is Proposition 2.3 of the paper.

---

## The Theorems in Lean

The two theorems are in [`Mhd/MainTheorem.lean`](Mhd/MainTheorem.lean). This is the first one:

```lean
theorem mhd_blowup :
    ∃ (T : ℝ) (f g : ℝ → ℝ × ℝ → ℝ × ℝ), 0 < T ∧ T ≤ 2 ∧
      SmoothOn ∞ (Icc 0 T) f ∧ SmoothOn ∞ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, (∀ x, divg (f t) x = 0) ∧ ∀ x, divg (g t) x = 0) ∧
      (∀ t ∈ Icc 0 T, ZeroMean (f t) ∧ ZeroMean (g t)) ∧
      BlowsUpAt T f g 0 0 := by
```

`MHD.mhd_blowup_data` is Theorem 1.2: it has the same form, for arbitrary data `u₀`, `B₀`. The definitions that these statements use are in [`Mhd/Defs.lean`](Mhd/Defs.lean), a file of about one hundred lines that imports only Mathlib. These two files are all that has to be read to know what is proved:

| In the paper | In `Mhd/Defs.lean` |
| --- | --- |
| functions on $\mathbb{T}^2$ | functions on $\mathbb{R}^2$ that are $2\pi$-periodic in each variable: `Periodic2` |
| $C^n(J\times\mathbb{T}^2)$, for an interval $J$ of times | `SmoothOn n J` |
| $\mathrm{div}$, $\mathrm{curl}$, $\nabla p$, $a\cdot\nabla v$ | `divg`, `curl`, `grad`, `adv` |
| zero mean | `ZeroMean` |
| $C^1$ solution of the system on $[0,T')$, with a pressure defined on the torus | `IsSolution` |
| norm of $L^\infty$, bound of the norm of $C^\alpha$ | `supNorm`, `HolderBound` |
| the solution exists, is unique and smooth, $\omega$ and $j$ blow up, $u$ and $B$ are bounded in $C^\alpha$ | `BlowsUpAt` |

**A second formulation.** The same two theorems are also proved in a form that does not use these definitions, written sentence by sentence from the text of the paper: the functions live on the quotient $(\mathbb{R}/2\pi\mathbb{Z})^2$, the derivatives are derivatives along translations of the torus, the means are integrals over the torus, the norms are those of $L^\infty$ and $C^\alpha$ of the torus, and $C^\infty([0,T]\times\mathbb{T}^2)$ is the space of the smooth functions on $[0,T)\times\mathbb{T}^2$ all of whose derivatives extend continuously to $t=T$. The statements are in [`Mhd/Audit/LiteralDefs.lean`](Mhd/Audit/LiteralDefs.lean), and `MHD.Literal.theorem_1_1` and `MHD.Literal.theorem_1_2` are proved in [`Mhd/Audit/Literal.lean`](Mhd/Audit/Literal.lean).

**Checks of the definitions.** [`Mhd/Audit/Checks.lean`](Mhd/Audit/Checks.lean) contains explicit solutions that fix all the signs of the equations, the proof that `SmoothOn ∞ (Icc 0 T)` means smooth up to $t=T$ in the sense of the paper, the relation of `supNorm` and `HolderBound` with the corresponding notions of Mathlib, and the theorem `MHD.Checks.no_continuation`: no $C^1$ solution with the same data exists on $[0,T')$ if $T'>T$, whatever the forces are after the time $T$.

**Size and axioms.** The formalization has 122 files, 31,064 lines and 2,665 theorems. It contains no `sorry`, no `axiom` and no `native_decide`, and it defines no macros and no notation. The proofs use only the three standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`:

```lean
import Mhd
#print axioms MHD.mhd_blowup
-- 'MHD.mhd_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms MHD.mhd_blowup_data
-- 'MHD.mhd_blowup_data' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Building and Verifying

**Prerequisites.** [`elan`](https://github.com/leanprover/elan), which selects `leanprover/lean4:v4.37.0-rc2` from the file `lean-toolchain`, and Python 3 for the scripts. The project depends on [Mathlib](https://github.com/leanprover-community/mathlib4) and on [TauCeti](https://github.com/TauCetiProject/TauCeti) `main-2026-12-12`, at the commits fixed in `lake-manifest.json`.

**1. Fetch the compiled dependencies.** From the root of the project:

```bash
lake exe cache get
lake cache get --package=TauCeti --mappings-only
```

Without them, `lake build` compiles all of Mathlib and the 718 modules of TauCeti that are used, which takes several hours.

**2. Build.**

```bash
lake build
```

It compiles the 122 modules of the project without errors or warnings. With two cores and 8 GB of memory it takes about 13 minutes.

**3. Audit.**

```bash
bash scripts/verify.sh
```

It builds the project, scans all the `.lean` files for `sorry`, `axiom`, `native_decide` and other constructs that could bypass the kernel or change the meaning of a statement, and asks Lean which axioms are used by *every* declaration of the library, following the proofs down to the core of Lean.

**4. Independent kernels (optional).**

```bash
bash scripts/kernels.sh
```

It exports the proofs, with everything that they use from Mathlib and TauCeti, and checks them again with two programs that are independent of the kernel of Lean: `con-leche`, which also compares the theorems with the text of the statements, compiled separately with Mathlib only, and `nanoda`. For this comparison the script writes in `.lake/export` two files with the statements and with `sorry` in the place of the proofs; they are the input of `con-leche`, and they are not part of the library. Both accept the proofs: `con-leche` checks 65,088 declarations and finds that the four theorems are exactly the statements, and `nanoda` checks 67,387 with the three standard axioms as the only ones permitted. With two cores the script takes about 4 minutes, and 8 GB of memory are enough.

---

## From the Paper to Lean

```text
mhd_blowup, mhd_blowup_data             Mhd/MainTheorem.lean             Theorems 1.1, 1.2
 ├─ IsSolution.unique                   Mhd/Cascade/Uniqueness.lean      uniqueness of C¹ solutions
 ├─ exists_blowup_solution(_data)       Mhd/Cascade/{Main,Data}.lean     §2.4, §2.5: the cascade
 │   ├─ exists_cascade                  Mhd/Cascade/Induction.lean       choice of the constants, induction
 │   ├─ isPump_phi₀                     Mhd/Cascade/InitialPump.lean     the initial pump
 │   ├─ exists_glued_solution           Mhd/Cascade/{Stream,Glue}.lean   Lemma 2.1, pressure, solution on [0,T)
 │   ├─ exists_limit                    Mhd/Cascade/HalfSpaceLimit.lean  forces smooth up to t = T
 │   ├─ exists_poisson                  Mhd/Cascade/Poisson.lean         Δ⁻¹ on 𝕋²
 │   └─ exists_holderBound              Mhd/Cascade/Holder.lean          bounds in C^α
 └─ one_step                            Mhd/Skeleton/OneStep.lean        Proposition 2.3
     ├─ exists_config                   Mhd/Background/*.lean            §§3-4: the pump and its linear flow
     ├─ exists_stage1                   Mhd/Stage1/Main.lean             Proposition 6.6 (first stage)
     │   ├─ exists_solver_sym           Mhd/Stage1/Solver.lean           Lemma 6.4
     │   └─ InX.gainP, InX.gainQ        Mhd/Stage1/Gain.lean             Lemma 6.5
     ├─ exists_stage2                   Mhd/Stage2/Main.lean             Proposition 8.7 (second stage)
     │   ├─ exists_kap0, exists_sig_ge  Mhd/Shear/*.lean                 §7: the unstable mode of the shear layer
     │   ├─ linmodel, exists_line       Mhd/Stage2/*.lean                Lemmas 8.3, 8.4
     │   └─ quad                        Mhd/Stage2/Quad.lean             Lemma 8.6
     └─ LayerData.isLayer               Mhd/Final/Assembly.lean          §9: the new layer has (a)-(d)
         ├─ residual_G, residual_F      Mhd/Phase/Residual.lean          Lemma 5.5: the equations of the layer
         ├─ forces1                     Mhd/Final/Forces.lean            Lemma 9.1
         ├─ IsO.Mol_sub, Mol_local      Mhd/Final/Moll2.lean             Lemma 9.2
         ├─ forces_final, size_phif     Mhd/Final/{PropA,Size}.lean      properties (a), (b)
         └─ rotates, current            Mhd/Final/{PropC,PropD}.lean     properties (c), (d)
```

### Map of the numbered results

The names are in the namespace `MHD`. The numbers in the last column refer to the list of differences below.

| Paper | Lean | File | Differences |
| --- | --- | --- | --- |
| **Theorem 1.1** | `mhd_blowup` | `Mhd/MainTheorem.lean` | none |
| **Theorem 1.2** | `mhd_blowup_data` | `Mhd/MainTheorem.lean` | none |
| Lemma 2.1 | `exists_glued_solution`, with `momentum_at`, `induction_at` | `Mhd/Cascade/Glue.lean` | 2 |
| Definition 2.2 (pump) | `IsPump`, `Rotates` | `Mhd/Skeleton/Pump.lean` | 1 |
| **Proposition 2.3 (one step)** | `OneStep` (statement), `one_step` (theorem) | `Mhd/Skeleton/{Pump,OneStep}.lean` | 1 |
| §2.4, §2.5 | `exists_cascade`, `exists_blowup_solution`, `exists_blowup_solution_data` | `Mhd/Cascade/{Induction,Main,Data}.lean` | |
| Definition 3.1 (eventually) | `ev`, a filter on `Config k` | `Mhd/Param/Config.lean` | 3 |
| Definition 3.2 (classes `O(δ)`) | `IsO` | `Mhd/Param/Classes.lean` | 1 |
| Lemma 4.1 | `exists_linFlow` | `Mhd/Background/LinearFlow.lean` | |
| Lemma 4.2 | `Config.Tu_shr`, `isO_vh`, `Config.vh_refl` | `Mhd/Phase/PullBack.lean`, `Mhd/Background/Labels.lean` | |
| Lemma 4.3 | `isO_YY_sub`, `isO_ee`, `isO_ν_ee`, `Config.YY_refl`, `Config.YY_tB` | `Mhd/Background/Labels.lean` | |
| Lemma 5.1 | `Config.br_sh`, `Config.lap_sh`, `Config.transport_sh`, `Config.increments_sh` | `Mhd/Phase/PullBack.lean` | |
| Lemma 5.2 | `brD_eq_div`, `brD_lapD_eq`, `Config.av_brk`, `Config.av_brk_lp` | `Mhd/Phase/{Algebra,OpBounds}.lean` | |
| Lemma 5.3 | `Config.slap_Sl`, `IsO.Sl`, `Config.Sl_rfl4` | `Mhd/Phase/SlowBound.lean` | |
| Lemma 5.4 | `Config.lp_Bo`, `Config.av_NS`, `IsO.NS`, `IsO.NS_sub`, `IsO.Ef`, `Config.supZ_Es`, `Config.Es_eq_zero`, `Config.Bo_rfl4` | `Mhd/Phase/StreamOp.lean` | |
| Lemma 5.5 | `Config.residual_G`, `Config.residual_F` | `Mhd/Phase/Residual.lean` | |
| Lemma 6.1 (propagation) | `Sol.isO`, from `Config.Sol.propagation` | `Mhd/Stage1/Propagation.lean` | 4 |
| Lemma 6.2 (exact control) | `Config.control_values`, `Config.T_four_Hin`, `isO_Hin`, `isO_solve` | `Mhd/Stage1/{Control,Solver}.lean` | 5 |
| Lemma 6.3 | `Config.AZ_of_AH` | `Mhd/Stage1/Solver.lean` | |
| Lemma 6.4 | `exists_solver_sym` | `Mhd/Stage1/Solver.lean` | 5 |
| Lemma 6.5 | `InX.gainP`, `InX.gainQ` | `Mhd/Stage1/Gain.lean` | |
| **Proposition 6.6 (first stage)** | `Stage1` (statement), `exists_stage1` (theorem) | `Mhd/Stage1/Main.lean` | |
| Lemma 7.1 (marginal mode) | *replaced by* `exists_kappac`, `Jr_pos`, `d1_Jr_pos`, `d1_Jr_neg`, `hardy` | `Mhd/Shear/{Jost,Hardy}.lean` | 6 |
| Lemma 7.2 (unstable mode) | *replaced by* `exists_kap0`, `gam_symm`, `gam_ode`, `exists_bound_Jo`, `Jo_tail` | `Mhd/Shear/{Mode,Secular,Uniform}.lean` | 6 |
| Lemma 7.3 (resolvent) | *replaced by* `Fw_le_of_two`, `Fw_le_resonant`, `exists_sig_ge` | `Mhd/Shear/{Lower,Secular}.lean` | 6 |
| Lemma 7.4 | *replaced by* `solver_nonresonant`, `solver_resonant` | `Mhd/Stage2/{LineNonRes,LineRes}.lean` | 6 |
| Remark 7.5 (numerical values) | not formalized; the proof does not use it | | |
| Lemma 8.1 (freezing) | `IsO.freeze` | `Mhd/Stage2/Window.lean` | |
| Lemma 8.2 | `Config.Ev_Dd`, `Config.Ev_BrF`, `Config.Ev_LF`, `Config.Ev_Tr` | `Mhd/Final/Eval.lean` | 7 |
| Lemma 8.3 | `linmodel` | `Mhd/Stage2/LinModel.lean` | 7 |
| Lemma 8.4 (solver) | `exists_line` | `Mhd/Stage2/LineAll.lean` | 7 |
| Definition 8.5 | `WX`, `WY` | `Mhd/Stage2/Classes2.lean` | 7 |
| Lemma 8.6 | `quad` | `Mhd/Stage2/Quad.lean` | 7 |
| **Proposition 8.7 (second stage)** | `Stage2` (statement), `exists_stage2` (theorem) | `Mhd/Stage2/Main.lean` | 7 |
| Remark 8.8 | commentary; the proof does not use it | | |
| Lemma 9.1 (forces) | `LayerData.forces1` | `Mhd/Final/Forces.lean` | |
| (9.4)–(9.7) | `LayerData.core_phi1`, `LayerData.vc`, `LayerData.core_phi2`, `LayerData.isO_vc` | `Mhd/Final/{CoreVort,Corr}.lean` | |
| Lemma 9.2 (mollifier) | `IsO.Mol_sub`, `norm_pdw_Mol_le`, `rfl3_Mol`, `Mol_local` | `Mhd/Final/Moll2.lean` | |
| Properties (a), (b), (c), (d) | `LayerData.forces_final`, `LayerData.size_phif`, `LayerData.size_psif`, `LayerData.core_final`, `LayerData.rotates`, `LayerData.current` | `Mhd/Final/{PropA,Size,CoreVort,PropC,PropD}.lean` | 8 |
| Appendix A (table of exponents) | the exponents are integers in the statements, and `linarith` and `omega` check every comparison | | |

### Differences with the text of the paper

The statements of Theorems 1.1 and 1.2 are those of the paper, and so are Definition 2.2 and Proposition 2.3. In the lemmas and in the proofs there are these differences.

1. **Derivatives.** The derivatives $\partial_t^i\partial_x^\alpha$ are words in the three partial derivatives, whose order does not matter.
2. **Lemma 2.1** is stated for the sequence of stream functions of the cascade, which is the form in which it is used, and the pressure is given by an explicit line integral. Poisson's equation on $\mathbb{T}^2$, with the time as a parameter, is solved by a Fourier series on $\mathbb{T}^3$ after a change of variable in time.
3. **Definition 3.1.** A configuration contains also the data given by Lemma 4.1 (the matrix $\Psi$ and the times $\tau_j$), so that all the objects of the construction are functions of the configuration.
4. **Section 6.** The weight $\mathsf p$ is defined as $1+\Lambda$ times the number of active pulses.
5. In Lemma 6.2 the values of $H$ near $\theta=\pm2L$, which are not used, are not stated. Lemma 6.4 gives also the values of $A$ near $\theta=\pm2L$ when there are no sources, which are needed for property (d).
6. **Section 7 is proved by a different argument, without spectral theory, and Lemmas 7.1–7.4 are not formalized as they are stated in the paper.** They are replaced by statements about the solution of $y''=(\kappa^2-V^{(\mu)})y$ which decays as $\theta\to+\infty$ (the Jost solution, `Jo κ μ`), and about $F(\kappa,\mu)=\mathrm{Re}(\overline{y(0)}y'(0))$ (`Fw`), which is, up to the sign, half the Wronskian of the two Jost solutions. The marginal wavenumber $\kappa_c$ and the unstable one, $\kappa_0(\mu)\in[\frac34\kappa_c,\frac54\kappa_c]$, are zeros of $F(\cdot,0)$ and of $F(\cdot,\mu)$; the mode is normalised by $\gamma(0)=1$; and the bounds $C$ and $C\mu^{-2}$ of the resolvent come from the lower bounds $|F|\ge c$ and $|F|\ge c\mu^2$. The two parts of Lemma 7.4 are proved directly for functions of all the variables, and they are the two cases of Lemma 8.4. So Lean checks everything that Sections 8 and 9 use from Section 7, but not the spectral statements of the text: the number of eigenvalues of $\mathsf H$, the analytic dependence on $\mu$ and the expansion of $\mathsf e(\mu)$.
7. **Section 8.** Lemma 8.2 is split into the rules that give the identity. Lemma 8.3 is stated for the solutions given by Lemma 8.4. The vanishing properties in the core are stated for all the components of a family at once, the base flow included, and Lemma 8.6 for general exponents. In Proposition 8.7 the bound $2^{n'}$ for the degrees is replaced by what is used: the set of indices is finite and does not depend on the configuration.
8. **Section 9.** The cut-off $\eta_{\mathrm f}$ is applied before the mollification in all the estimates, so that they hold for all $(t,x)$. The derivative $d'$ is bounded by $L^n\Lambda^{157}$ instead of $L^n\Lambda^{156}$, which is enough for (B3), and $\epsilon_2$ is obtained from $d$ and from the exact value of the vorticity at the origin.

### How the proof is organised in Lean

* **One algebra of smooth functions.** `SF E 𝕜` is the commutative ring of the $C^\infty$ functions on `E`, with its derivations. All the objects are globally smooth, so the identities of Sections 2, 5 and 8 are identities in a ring, proved with `ring` and `linear_combination`, and only the *bounds* are restricted to regions.
* **"Eventually" is a filter** (`ev k`) on the type `Config k` of all the configurations, with the order of the quantifiers of Definition 3.1: $Q_1$, then $c$, then $m$ and $L$. `IsO 𝓕 F δ` is Definition 3.2: *every* word of derivatives of `F` is bounded by `cost · Lᴺ · δ`, with an `N` that depends on the word but not on the configuration.
* **Families of waves** $(F_{j\ell})$ are elements of the monoid algebra of $\mathbb{N}\times\mathbb{Z}$ over the ring of profiles, so that products, brackets and the evaluation $\sum F_{j\ell}(\eta\varrho)^j e^{i\ell\vartheta}$ are ring homomorphisms.

[`NOTES.md`](NOTES.md) explains the vocabulary of the code, folder by folder.

| Folder | Lines | Contents |
| --- | --- | --- |
| `Mhd/Calc` | 921 | The algebra `SF` of smooth functions, partial derivatives, integral operators, bounds |
| `Mhd/Skeleton` | 139 | Definition 2.2, statement and proof of Proposition 2.3 |
| `Mhd/Cascade` | 4,140 | §2: Lemma 2.1, initial pump, induction, forces smooth up to $T$, pressure, uniqueness, blow-up, Hölder bounds, arbitrary data |
| `Mhd/Param` | 1,135 | §3: configurations, "eventually", the classes `O(δ)`, weights |
| `Mhd/Background` | 1,795 | §4: linear flow near the origin, times of the pulses, moving coordinates, straightened labels |
| `Mhd/Phase` | 3,107 | §5: functions of one fast phase, pull-back, averages, slow Poisson equation, stream function, equations of the layer |
| `Mhd/Stage1` | 4,033 | §6: pulses, model problem, propagation, exact control, first stage |
| `Mhd/Shear` | 2,304 | §7: shear layer, Jost solutions, marginal wavenumber, unstable mode, lower bounds of the Wronskian |
| `Mhd/Stage2` | 6,474 | §8: families of waves, linear problem, quadratic terms, second stage |
| `Mhd/Final` | 6,068 | §9: assembly, forces, correction, mollification, properties (a)–(d) |
| `Mhd/Audit` | 674 | Second formulation of the theorems, and checks of the definitions (not used in the proofs) |

---

## General Results Proved Along the Way

* **Uniqueness of $C^1$ solutions of the ideal MHD system on $\mathbb{T}^2$**, by the energy method: `MHD.IsSolution.unique` (`Mhd/Cascade/Uniqueness.lean`).
* **The inverse of the Laplacian on $\mathbb{T}^2$** for functions which depend smoothly on time: `MHD.exists_poisson` (`Mhd/Cascade/Poisson.lean`).
* **Smooth limits up to the boundary**: a sequence of smooth functions whose derivatives of all orders converge uniformly for $t\le T$ has a limit that is smooth up to $t=T$ (with Seeley's extension, from TauCeti): `MHD.exists_limit` (`Mhd/Cascade/HalfSpaceLimit.lean`).
* **The Newtonian potential in the plane with a time parameter**: `MHD.newt`, `MHD.lap_newt`, `MHD.norm_newt_le` (`Mhd/Phase/Newton.lean`), on top of the planar potential theory of TauCeti.
* **Jost solutions of $y''=(\kappa^2-V)y$** with complex potentials of compact support, with bounds for all the derivatives which are uniform in the parameters: `Mhd/Shear/{ODE,Gronwall,Jost,Uniform}.lean`.
* **Mollifiers of high order** $1-(1-S)^R$, whose error is $O(\varepsilon^R)$: `Mhd/Final/{Moll,Moll2}.lean`.
