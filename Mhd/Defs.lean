/-
Definitions needed to state Theorems 1.1 and 1.2 of
"Finite-time blow-up for the two-dimensional ideal MHD equations with smooth forcing"
(`MHD_2D_Forced_Blowup.pdf`).

Everything a reader must check by hand is in this file and in the statements of
`Mhd/MainTheorem.lean`.  Functions on the torus `𝕋² = (ℝ / 2πℤ)²` are represented as functions on
`ℝ × ℝ` which are `2π`-periodic in each variable.  A time dependent field is a function
`ℝ → ℝ × ℝ → ℝ × ℝ`; only its values for the times in the interval under consideration matter.
-/
import Mathlib

open Real Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace MHD

/-- `f` is `2π`-periodic in each of the two variables. -/
def Periodic2 {E : Type*} (f : ℝ × ℝ → E) : Prop :=
  ∀ x y : ℝ, f (x + 2 * π, y) = f (x, y) ∧ f (x, y + 2 * π) = f (x, y)

/-- The partial derivative `∂₁ a`. -/
def pd₁ (a : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := deriv (fun s => a (s, x.2)) x.1

/-- The partial derivative `∂₂ a`. -/
def pd₂ (a : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := deriv (fun s => a (x.1, s)) x.2

/-- The divergence `∂₁ v₁ + ∂₂ v₂`. -/
def divg (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  pd₁ (fun y => (v y).1) x + pd₂ (fun y => (v y).2) x

/-- The scalar curl `∂₁ v₂ - ∂₂ v₁`: the vorticity `ω` if `v = u`, the electric current `j` if
`v = B`. -/
def curl (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  pd₁ (fun y => (v y).2) x - pd₂ (fun y => (v y).1) x

/-- The gradient `(∂₁ p, ∂₂ p)`. -/
def grad (p : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (pd₁ p x, pd₂ p x)

/-- The transport term `a · ∇v = (a₁ ∂₁v₁ + a₂ ∂₂v₁, a₁ ∂₁v₂ + a₂ ∂₂v₂)`. -/
def adv (a v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((a x).1 * pd₁ (fun y => (v y).1) x + (a x).2 * pd₂ (fun y => (v y).1) x,
   (a x).1 * pd₁ (fun y => (v y).2) x + (a x).2 * pd₂ (fun y => (v y).2) x)

/-- The mean `(2π)⁻² ∫_{𝕋²} v` of a vector field on the torus is zero. -/
def ZeroMean (v : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), (v (x, y)).1) = 0 ∧
  (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), (v (x, y)).2) = 0

/-- The field `f` is of class `C^n` on `J × 𝕋²`, where `J` is an interval of times.  If `J` contains
one of its end points then this means, as usual, that the derivatives are continuous up to that end
point.  In particular `SmoothOn ∞ (Icc 0 T) f` is the statement `f ∈ C^∞([0,T] × 𝕋²; ℝ²)`. -/
def SmoothOn (n : ℕ∞ω) (J : Set ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ × ℝ → E) : Prop :=
  ContDiffOn ℝ n (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (J ×ˢ univ) ∧ ∀ t ∈ J, Periodic2 (f t)

/-- `(u, B, p)` is a `C¹` solution on `[0, T') × 𝕋²` of the ideal incompressible MHD system

  `∂ₜu + u·∇u + ∇p = B·∇B + f`,  `∂ₜB + u·∇B = B·∇u + g`,  `div u = div B = 0`     (1.1)

with forces `f` and `g`.  The fields `u, B` are `C¹` in `(t, x)`, the pressure `p(t, ·)` is a `C¹`
function *on the torus* for each `t`, and the equations hold at every point of `[0, T') × 𝕋²`
(at `t = 0` the derivative in time is the one-sided one). -/
structure IsSolution (T' : ℝ) (f g u B : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ → ℝ × ℝ → ℝ) : Prop where
  u_C1 : SmoothOn 1 (Ico 0 T') u
  B_C1 : SmoothOn 1 (Ico 0 T') B
  p_C1 : ∀ t ∈ Ico 0 T', ContDiff ℝ 1 (p t) ∧ Periodic2 (p t)
  div_u : ∀ t ∈ Ico 0 T', ∀ x, divg (u t) x = 0
  div_B : ∀ t ∈ Ico 0 T', ∀ x, divg (B t) x = 0
  momentum : ∀ t ∈ Ico 0 T', ∀ x,
    derivWithin (fun s => u s x) (Ico 0 T') t + adv (u t) (u t) x + grad (p t) x
      = adv (B t) (B t) x + f t x
  induction : ∀ t ∈ Ico 0 T', ∀ x,
    derivWithin (fun s => B s x) (Ico 0 T') t + adv (u t) (B t) x = adv (B t) (u t) x + g t x

/-- The supremum norm `‖a‖_{L^∞}` of a function, as an extended nonnegative number. -/
def supNorm (a : ℝ × ℝ → ℝ) : ENNReal := ⨆ x, ENNReal.ofReal |a x|

/-- `C` is a bound for the norm of `v` in `C^α(𝕋²)`: both the supremum of `|v|` and the Hölder
quotients of exponent `α` are at most `C`. -/
def HolderBound (α C : ℝ) (v : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ x, ‖v x‖ ≤ C) ∧ ∀ x y, ‖v x - v y‖ ≤ C * ‖x - y‖ ^ α

/-- The forced system (1.1) with initial data `u₀, B₀` develops a singularity at time `T`: there is a
solution `(u, B)`, smooth on `[0, T) × 𝕋²`, which is unique in the class of `C¹` solutions, on
`[0, T')` for every `T' ≤ T`; the vorticity and the current blow up in `L^∞` as `t ↑ T`, and the
fields stay bounded in `C^α` for every `α ∈ (0, 1)`. -/
def BlowsUpAt (T : ℝ) (f g : ℝ → ℝ × ℝ → ℝ × ℝ) (u₀ B₀ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ (u B : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ → ℝ × ℝ → ℝ),
    -- the solution exists and is smooth
    IsSolution T f g u B p ∧ u 0 = u₀ ∧ B 0 = B₀ ∧
    SmoothOn ∞ (Ico 0 T) u ∧ SmoothOn ∞ (Ico 0 T) B ∧ SmoothOn ∞ (Ico 0 T) p ∧
    -- it is unique
    (∀ T' ≤ T, ∀ (u' B' : ℝ → ℝ × ℝ → ℝ × ℝ) (p' : ℝ → ℝ × ℝ → ℝ),
      IsSolution T' f g u' B' p' → u' 0 = u₀ → B' 0 = B₀ →
        ∀ t ∈ Ico 0 T', u' t = u t ∧ B' t = B t) ∧
    -- blow-up of the vorticity and of the current, (1.2)
    Tendsto (fun t => supNorm (curl (u t))) (𝓝[<] T) (𝓝 ⊤) ∧
    Tendsto (fun t => supNorm (curl (B t))) (𝓝[<] T) (𝓝 ⊤) ∧
    -- uniform bounds in Hölder spaces
    ∀ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T, HolderBound α C (u t) ∧ HolderBound α C (B t)

end MHD
