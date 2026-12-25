/-
Polar coordinates for a solution of a linear system in the plane, used in the proof of Lemma 4.1.
-/
import Mathlib

open Set Filter Topology MeasureTheory

noncomputable section

namespace MHD

/-- A curve `(a, b)` with `a' = B a - T b`, `b' = B b + T a` is `e^β (cos Θ, sin Θ)`, with `Θ' = T`,
`β' = B`. -/
theorem exists_phase {U : Set ℝ} (hU : IsOpen U) (hc : U.OrdConnected) {s : ℝ} (hs : s ∈ U)
    {a b T B : ℝ → ℝ} (ha : ∀ t ∈ U, HasDerivAt a (B t * a t - T t * b t) t)
    (hb : ∀ t ∈ U, HasDerivAt b (B t * b t + T t * a t) t) (hT : ContinuousOn T U)
    (hB : ContinuousOn B U) (h1 : a s = 1) (h0 : b s = 0) :
    ∃ Θ β : ℝ → ℝ, Θ s = 0 ∧ β s = 0 ∧
      (∀ t ∈ U, HasDerivAt Θ (T t) t ∧ HasDerivAt β (B t) t) ∧
      ∀ t ∈ U, a t = Real.exp (β t) * Real.cos (Θ t) ∧ b t = Real.exp (β t) * Real.sin (Θ t) := by
  have ftc : ∀ f : ℝ → ℝ, ContinuousOn f U → ∀ t ∈ U, HasDerivAt (fun t => ∫ x in s..t, f x) (f t) t := by
    intro f hf t ht
    have hsub : uIcc s t ⊆ U := hc.uIcc_subset hs ht
    exact intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter hU t ht) (hf.continuousAt (hU.mem_nhds ht))
  set Θ : ℝ → ℝ := fun t => ∫ x in s..t, T x with hΘ
  set β : ℝ → ℝ := fun t => ∫ x in s..t, B x with hβ
  have dΘ := ftc T hT
  have dβ := ftc B hB
  have hpre : IsPreconnected U := hc.isPreconnected
  -- the two constants of the motion
  have key : ∀ t ∈ U, Real.exp (-β t) * (Real.cos (Θ t) * a t + Real.sin (Θ t) * b t) = 1 ∧
      Real.exp (-β t) * (-Real.sin (Θ t) * a t + Real.cos (Θ t) * b t) = 0 := by
    have dF : ∀ t ∈ U, HasDerivAt
        (fun t => Real.exp (-β t) * (Real.cos (Θ t) * a t + Real.sin (Θ t) * b t)) 0 t := by
      intro t ht
      have h2 := ((dβ t ht).neg.exp).mul ((((dΘ t ht).cos).mul (ha t ht)).add
        (((dΘ t ht).sin).mul (hb t ht)))
      refine h2.congr_deriv ?_
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
      ring
    have dG : ∀ t ∈ U, HasDerivAt
        (fun t => Real.exp (-β t) * (-Real.sin (Θ t) * a t + Real.cos (Θ t) * b t)) 0 t := by
      intro t ht
      have h2 := ((dβ t ht).neg.exp).mul ((((dΘ t ht).sin).neg.mul (ha t ht)).add
        (((dΘ t ht).cos).mul (hb t ht)))
      refine h2.congr_deriv ?_
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
      ring
    have e0 : Θ s = 0 := intervalIntegral.integral_same
    have e1 : β s = 0 := intervalIntegral.integral_same
    intro t ht
    constructor
    · have := hU.is_const_of_deriv_eq_zero hpre
        (fun x hx => (dF x hx).differentiableAt.differentiableWithinAt) (fun x hx => (dF x hx).deriv)
        ht hs
      rw [this, e0, e1, h1, h0]; simp
    · have := hU.is_const_of_deriv_eq_zero hpre
        (fun x hx => (dG x hx).differentiableAt.differentiableWithinAt) (fun x hx => (dG x hx).deriv)
        ht hs
      rw [this, e0, e1, h1, h0]; simp
  refine ⟨Θ, β, intervalIntegral.integral_same, intervalIntegral.integral_same,
    fun t ht => ⟨dΘ t ht, dβ t ht⟩, fun t ht => ?_⟩
  obtain ⟨k1, k2⟩ := key t ht
  have he : Real.exp (-β t) ≠ 0 := (Real.exp_pos _).ne'
  have k2' := (mul_eq_zero.1 k2).resolve_left he
  have k1' : Real.cos (Θ t) * a t + Real.sin (Θ t) * b t = Real.exp (β t) := by
    rw [Real.exp_neg] at k1
    field_simp at k1
    exact k1
  have hcs := Real.sin_sq_add_cos_sq (Θ t)
  constructor
  · rw [← k1']; linear_combination (-a t) * hcs - Real.sin (Θ t) * k2'
  · rw [← k1']; linear_combination (-b t) * hcs + Real.cos (Θ t) * k2'

/-- The derivatives `T, B` of the phase and of the logarithm of the length, for a given curve. -/
theorem polar_identities {a b a' b' : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    a' = (a * a' + b * b') / (a ^ 2 + b ^ 2) * a - (a * b' - a' * b) / (a ^ 2 + b ^ 2) * b ∧
      b' = (a * a' + b * b') / (a ^ 2 + b ^ 2) * b + (a * b' - a' * b) / (a ^ 2 + b ^ 2) * a := by
  constructor <;> field_simp <;> ring

/-- A two-sided Gronwall inequality: if `E ≥ 0` and `|E'| ≤ σ' E` on an interval then
`E(t) ≤ E(s) exp |σ(t) - σ(s)|`. -/
theorem le_exp_of_abs_deriv_le {E E' σ σ' : ℝ → ℝ} {α ω s : ℝ} (hs : s ∈ Icc α ω)
    (hE : ∀ t ∈ Icc α ω, HasDerivAt E (E' t) t) (hσ : ∀ t ∈ Icc α ω, HasDerivAt σ (σ' t) t)
    (hb : ∀ t ∈ Icc α ω, |E' t| ≤ σ' t * E t) (h0 : ∀ t ∈ Icc α ω, 0 ≤ E t) :
    ∀ t ∈ Icc α ω, E t ≤ E s * Real.exp |σ t - σ s| := by
  intro t ht
  have hint : interior (Icc α ω) ⊆ Icc α ω := interior_subset
  rcases le_total s t with h | h
  · -- `E exp(-σ)` is nonincreasing
    have hd : ∀ x ∈ Icc α ω, HasDerivAt (fun x => E x * Real.exp (-σ x))
        ((E' x - σ' x * E x) * Real.exp (-σ x)) x := fun x hx =>
      ((hE x hx).mul (hσ x hx).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
    have hanti : AntitoneOn (fun x => E x * Real.exp (-σ x)) (Icc α ω) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc α ω)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (hint hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hd x (hint hx)).deriv]
      have h1 := (abs_le.1 (hb x (hint hx))).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have h1 : E t * Real.exp (-σ t) ≤ E s * Real.exp (-σ s) := hanti hs ht h
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (σ t)).le
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at h3
    simp only [neg_add_cancel, Real.exp_zero, mul_one] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h0 s hs))
    calc -σ s + σ t = σ t - σ s := by ring
      _ ≤ _ := le_abs_self _
  · -- `E exp σ` is nondecreasing
    have hd : ∀ x ∈ Icc α ω, HasDerivAt (fun x => E x * Real.exp (σ x))
        ((E' x + σ' x * E x) * Real.exp (σ x)) x := fun x hx =>
      ((hE x hx).mul (hσ x hx).exp).congr_deriv (by ring)
    have hmono : MonotoneOn (fun x => E x * Real.exp (σ x)) (Icc α ω) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc α ω)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (hint hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hd x (hint hx)).deriv]
      have h1 := (abs_le.1 (hb x (hint hx))).1
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have h1 : E t * Real.exp (σ t) ≤ E s * Real.exp (σ s) := hmono ht hs h
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-σ t)).le
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at h3
    simp only [add_neg_cancel, Real.exp_zero, mul_one] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h0 s hs))
    calc σ s + -σ t = -(σ t - σ s) := by ring
      _ ≤ _ := neg_le_abs _

end MHD
