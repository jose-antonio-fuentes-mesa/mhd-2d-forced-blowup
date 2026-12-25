/-
A second formulation of Theorems 1.1 and 1.2, written directly from the text of the paper, sentence by
sentence, and independent of `Mhd/Defs.lean`: it only uses Mathlib. Here the functions are defined on the
quotient `𝕋² = (ℝ/2πℤ)²`, the partial derivatives are derivatives along translations of the torus, the mean
is an integral over the torus, the norms of `L^∞` and `C^α` are those of the torus, and `C^∞([0,T] × 𝕋²)` is
defined as in the paragraph that follows Theorem 1.1.

`Mhd/Audit/Literal.lean` deduces these statements from `mhd_blowup` and `mhd_blowup_data`.
-/
import Mathlib

open Real Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

noncomputable section

namespace MHD.Literal

/-- The torus `𝕋² = (ℝ/2πℤ)²`. -/
abbrev T2 : Type := AddCircle (2 * π) × AddCircle (2 * π)

/-- The length of the circle is positive; Mathlib needs it to define the measure of the torus. -/
instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The projection of `ℝ²` onto `𝕋²`. -/
def pr (x : ℝ × ℝ) : T2 := (x.1, x.2)

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F ∈ C^n(J × 𝕋²)`, where `J` is an interval of times. -/
def CnOn (n : ℕ∞ω) (J : Set ℝ) (F : ℝ → T2 → E) : Prop :=
  ContDiffOn ℝ n (fun q : ℝ × (ℝ × ℝ) => F q.1 (pr q.2)) (J ×ˢ univ)

/-- "Here `C^∞([0,T] × 𝕋²)` is the space of the smooth functions on `[0,T) × 𝕋²` all of whose derivatives
extend continuously to `t = T`." (The value at `t = T` is the one of the extension.) -/
def SmoothUpTo (T : ℝ) (F : ℝ → T2 → E) : Prop :=
  CnOn ∞ (Ico 0 T) F ∧ ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 (pr q.2)) (Icc 0 T ×ˢ univ) ∧
    ∀ n : ℕ, ∃ D : ℝ × (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × (ℝ × ℝ)) E,
      ContinuousOn D (Icc 0 T ×ˢ univ) ∧
        EqOn D (iteratedFDerivWithin ℝ n (fun q : ℝ × (ℝ × ℝ) => F q.1 (pr q.2)) (Ico 0 T ×ˢ univ))
          (Ico 0 T ×ˢ univ)

/-- The partial derivative `∂₁v` of a function on the torus. -/
def d₁ (v : T2 → E) (z : T2) : E := deriv (fun s : ℝ => v (z + pr (s, 0))) 0
/-- The partial derivative `∂₂v` of a function on the torus. -/
def d₂ (v : T2 → E) (z : T2) : E := deriv (fun s : ℝ => v (z + pr (0, s))) 0
/-- The derivative `∂ₜF(t, z)`; at `t = 0` it is the one-sided derivative. -/
def dt (F : ℝ → T2 → E) (t : ℝ) (z : T2) : E := derivWithin (fun s => F s z) (Ici 0) t

end Calculus

/-- `(a·∇)v = a₁ ∂₁v + a₂ ∂₂v`. -/
def conv (a v : T2 → ℝ × ℝ) (z : T2) : ℝ × ℝ := (a z).1 • d₁ v z + (a z).2 • d₂ v z
/-- `∇p = (∂₁p, ∂₂p)`. -/
def nabla (p : T2 → ℝ) (z : T2) : ℝ × ℝ := (d₁ p z, d₂ p z)
/-- `div v = ∂₁v₁ + ∂₂v₂`. -/
def dv (v : T2 → ℝ × ℝ) (z : T2) : ℝ := (d₁ v z).1 + (d₂ v z).2
/-- `∂₁v₂ - ∂₂v₁`: the vorticity `ω` if `v = u`, the electric current `j` if `v = B`. -/
def rot (v : T2 → ℝ × ℝ) (z : T2) : ℝ := (d₁ v z).2 - (d₂ v z).1

/-- "By a `C¹` solution on `[0,T')` we mean two fields `u, B ∈ C¹([0,T') × 𝕋²; ℝ²)` for which there is a
function `p` on `[0,T') × 𝕋²`, with `p(t,·) ∈ C¹(𝕋²)` for each `t`, such that (1.1) holds at every point." -/
def IsC1Solution (T' : ℝ) (f g u B : ℝ → T2 → ℝ × ℝ) : Prop :=
  CnOn 1 (Ico 0 T') u ∧ CnOn 1 (Ico 0 T') B ∧
    ∃ p : ℝ → T2 → ℝ, ∀ t ∈ Ico 0 T', ContDiff ℝ 1 (fun x => p t (pr x)) ∧ ∀ z : T2,
      dt u t z + conv (u t) (u t) z + nabla (p t) z = conv (B t) (B t) z + f t z ∧
      dt B t z + conv (u t) (B t) z = conv (B t) (u t) z + g t z ∧
      dv (u t) z = 0 ∧ dv (B t) z = 0

/-- The norm of `C^α(𝕋²)`: the supremum of `|v|` plus the Hölder seminorm for the distance of the torus.
(The norm of `ℝ²` is `max(|v₁|, |v₂|)`, which is equivalent to the Euclidean one.) -/
def holderNorm (α : ℝ) (v : T2 → ℝ × ℝ) : ℝ≥0∞ :=
  (⨆ z, ‖v z‖ₑ) + ⨆ (z : T2) (w : T2) (_ : z ≠ w), ‖v z - v w‖ₑ / edist z w ^ α

/-- "The solution of (1.1) with `u(0) = u₀` and `B(0) = B₀` exists, is unique and is `C^∞` on `[0,T) × 𝕋²`,
satisfies (1.2), and is bounded in `C^α` for `t < T`, for every `α ∈ (0,1)`." -/
def Singular (T : ℝ) (f g : ℝ → T2 → ℝ × ℝ) (u₀ B₀ : T2 → ℝ × ℝ) : Prop :=
  ∃ u B : ℝ → T2 → ℝ × ℝ,
    -- the solution exists ...
    (IsC1Solution T f g u B ∧ u 0 = u₀ ∧ B 0 = B₀) ∧
    -- ... it is unique among `C¹` solutions, on `[0,T')` for every `T' ≤ T` ...
    (∀ T' ≤ T, ∀ u' B' : ℝ → T2 → ℝ × ℝ, IsC1Solution T' f g u' B' → u' 0 = u₀ → B' 0 = B₀ →
      ∀ t ∈ Ico 0 T', u' t = u t ∧ B' t = B t) ∧
    -- ... and it is `C^∞` on `[0,T) × 𝕋²`
    CnOn ∞ (Ico 0 T) u ∧ CnOn ∞ (Ico 0 T) B ∧
    -- (1.2): `lim_{t↑T} ‖ω(t)‖_{L^∞} = lim_{t↑T} ‖j(t)‖_{L^∞} = +∞`
    Tendsto (fun t => eLpNorm (rot (u t)) ⊤ volume) (𝓝[<] T) (𝓝 ⊤) ∧
    Tendsto (fun t => eLpNorm (rot (B t)) ⊤ volume) (𝓝[<] T) (𝓝 ⊤) ∧
    -- `sup_{t<T} (‖u(t)‖_{C^α} + ‖B(t)‖_{C^α}) < ∞` for every `α ∈ (0,1)`
    ∀ α ∈ Ioo (0 : ℝ) 1, ⨆ t ∈ Ico 0 T, (holderNorm α (u t) + holderNorm α (B t)) < ⊤

/-- **Theorem 1.1**, sentence by sentence. -/
def Theorem_1_1 : Prop :=
  -- "There exist `T ∈ (0,2]` and vector fields `f, g ∈ C^∞([0,T] × 𝕋²; ℝ²)`,"
  ∃ T ∈ Ioc (0 : ℝ) 2, ∃ f g : ℝ → T2 → ℝ × ℝ, SmoothUpTo T f ∧ SmoothUpTo T g ∧
    -- "divergence free"
    (∀ t ∈ Icc 0 T, (∀ z, dv (f t) z = 0) ∧ ∀ z, dv (g t) z = 0) ∧
    -- "and with zero mean,"
    (∀ t ∈ Icc 0 T, (∫ z, f t z) = 0 ∧ (∫ z, g t z) = 0) ∧
    -- "such that the solution of (1.1) with initial data `u(0) = B(0) = 0` ..."
    Singular T f g 0 0

/-- **Theorem 1.2**, sentence by sentence. -/
def Theorem_1_2 : Prop :=
  -- "For all divergence-free initial data `u₀, B₀ ∈ C^∞(𝕋²; ℝ²)`"
  ∀ u₀ B₀ : T2 → ℝ × ℝ, ContDiff ℝ ∞ (fun x => u₀ (pr x)) → ContDiff ℝ ∞ (fun x => B₀ (pr x)) →
    (∀ z, dv u₀ z = 0) → (∀ z, dv B₀ z = 0) →
    -- "there are `T ∈ (0,2]` and divergence-free forces `f, g ∈ C^∞([0,T] × 𝕋²; ℝ²)`"
    ∃ T ∈ Ioc (0 : ℝ) 2, ∃ f g : ℝ → T2 → ℝ × ℝ, SmoothUpTo T f ∧ SmoothUpTo T g ∧
      (∀ t ∈ Icc 0 T, (∀ z, dv (f t) z = 0) ∧ ∀ z, dv (g t) z = 0) ∧
      -- "such that the solution of (1.1) with `u(0) = u₀` and `B(0) = B₀` ..."
      Singular T f g u₀ B₀ ∧
      -- "If `u₀` has zero mean, so does `f`; if `B₀` has zero mean, so does `g`."
      ((∫ z, u₀ z) = 0 → ∀ t ∈ Icc 0 T, (∫ z, f t z) = 0) ∧
      ((∫ z, B₀ z) = 0 → ∀ t ∈ Icc 0 T, (∫ z, g t z) = 0)

end MHD.Literal
