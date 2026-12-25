/-
Integrals of continuous functions on the period cell `[0, 2π]²`, used in the energy estimate.
-/
import Mhd.Defs

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

/-- `∫_{[0,2π]²} F`. -/
def cellI (F : ℝ × ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), F (x, y)

theorem two_pi_nonneg : (0 : ℝ) ≤ 2 * π := by positivity

theorem cont_inner {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous fun x : ℝ => ∫ y in (0 : ℝ)..(2 * π), F (x, y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => F (x, y)) (by simpa [Function.uncurry_def] using hF) _ _

theorem ii_inner {F : ℝ × ℝ → ℝ} (hF : Continuous F) (x a b : ℝ) :
    IntervalIntegrable (fun y => F (x, y)) volume a b :=
  (hF.comp (Continuous.prodMk_right x)).intervalIntegrable _ _

theorem cellI_add {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    cellI (fun x => F x + G x) = cellI F + cellI G := by
  rw [cellI, cellI, cellI, ← intervalIntegral.integral_add
    ((cont_inner hF).intervalIntegrable _ _) ((cont_inner hG).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral.integral_add (ii_inner hF x _ _) (ii_inner hG x _ _)

theorem cellI_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) : cellI (fun x => c * F x) = c * cellI F := by
  simp [cellI, intervalIntegral.integral_const_mul]

theorem cellI_neg (F : ℝ × ℝ → ℝ) : cellI (fun x => -F x) = -cellI F := by
  simp [cellI, intervalIntegral.integral_neg]

theorem cellI_mono {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, F x ≤ G x) : cellI F ≤ cellI G := by
  refine intervalIntegral.integral_mono_on two_pi_nonneg ((cont_inner hF).intervalIntegrable _ _)
    ((cont_inner hG).intervalIntegrable _ _) fun x _ => ?_
  exact intervalIntegral.integral_mono_on two_pi_nonneg (ii_inner hF x _ _) (ii_inner hG x _ _)
    fun y _ => h _

theorem cellI_nonneg {F : ℝ × ℝ → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ cellI F :=
  intervalIntegral.integral_nonneg two_pi_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg two_pi_nonneg fun _ _ => h _

theorem cellI_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    cellI F = ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), F (x, y) := by
  refine intervalIntegral_intervalIntegral_swap ?_
  have := (hF.continuousOn (s := (uIcc 0 (2 * π)) ×ˢ (uIcc 0 (2 * π)))).integrableOn_compact
    (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)
  exact this.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- A periodic function is determined by its values on the cell. -/
theorem Periodic2.exists_cell {E : Type*} {F : ℝ × ℝ → E} (hF : Periodic2 F) (x : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, y.1 ∈ Icc (0 : ℝ) (2 * π) ∧ y.2 ∈ Icc (0 : ℝ) (2 * π) ∧ F x = F y := by
  have h1 : Function.Periodic (fun s : ℝ => F (s, x.2)) (2 * π) := fun s => (hF s x.2).1
  obtain ⟨a, ha, hae⟩ := h1.exists_mem_Ico₀ (by positivity) x.1
  have h2 : Function.Periodic (fun s : ℝ => F (a, s)) (2 * π) := fun s => (hF a s).2
  obtain ⟨b, hb, hbe⟩ := h2.exists_mem_Ico₀ (by positivity) x.2
  exact ⟨(a, b), ⟨ha.1, ha.2.le⟩, ⟨hb.1, hb.2.le⟩, hae.trans hbe⟩

theorem eq_zero_of_cellI_eq_zero {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hp : Periodic2 F)
    (h0 : ∀ x, 0 ≤ F x) (h : cellI F = 0) (x : ℝ × ℝ) : F x = 0 := by
  obtain ⟨y, h1, h2, h3⟩ := hp.exists_cell x
  rw [h3]
  by_contra hne
  have hpos : 0 < F y := lt_of_le_of_ne (h0 y) (Ne.symm hne)
  have h2p : (0 : ℝ) < 2 * π := by positivity
  have i1 : 0 < ∫ s in (0 : ℝ)..(2 * π), F (y.1, s) :=
    intervalIntegral.integral_pos h2p (hF.comp (Continuous.prodMk_right y.1)).continuousOn
      (fun s _ => h0 _) ⟨y.2, h2, hpos⟩
  have i2 : 0 < cellI F :=
    intervalIntegral.integral_pos h2p (cont_inner hF).continuousOn
      (fun s _ => intervalIntegral.integral_nonneg two_pi_nonneg fun y _ => h0 _) ⟨y.1, h1, i1⟩
  exact i2.ne' h

/-! ### Partial derivatives of `C¹` functions of `x` -/

theorem hasDerivAt_pd₁ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun s => F (s, y)) (pd₁ F (x, y)) x := by
  have : DifferentiableAt ℝ (fun s : ℝ => F (s, y)) x :=
    ((hF.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const y))) x
  exact this.hasDerivAt

theorem hasDerivAt_pd₂ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun s => F (x, s)) (pd₂ F (x, y)) y := by
  have : DifferentiableAt ℝ (fun s : ℝ => F (x, s)) y :=
    ((hF.differentiable one_ne_zero).comp ((differentiable_const x).prodMk differentiable_id)) y
  exact this.hasDerivAt

theorem pd₁_eq_fderiv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x : ℝ × ℝ) :
    pd₁ F x = fderiv ℝ F x (1, 0) := by
  have h := ((hF.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  exact h.deriv

theorem pd₂_eq_fderiv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x : ℝ × ℝ) :
    pd₂ F x = fderiv ℝ F x (0, 1) := by
  have h := ((hF.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  exact h.deriv

theorem continuous_pd₁ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (pd₁ F) := by
  rw [funext (pd₁_eq_fderiv hF)]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuous_pd₂ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (pd₂ F) := by
  rw [funext (pd₂_eq_fderiv hF)]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem cellI_pd₂ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hp : Periodic2 F) : cellI (pd₂ F) = 0 := by
  have : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * π), pd₂ F (x, y) = 0 := by
    intro x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (x, s))
      (fun y _ => hasDerivAt_pd₂ hF x y) (ii_inner (continuous_pd₂ hF) x _ _)]
    have := (hp x 0).2
    rw [zero_add] at this
    rw [this, sub_self]
  simp [cellI, this]

theorem cellI_pd₁ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hp : Periodic2 F) : cellI (pd₁ F) = 0 := by
  rw [cellI_swap (continuous_pd₁ hF)]
  have : ∀ y : ℝ, ∫ x in (0 : ℝ)..(2 * π), pd₁ F (x, y) = 0 := by
    intro y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (s, y))
      (fun x _ => hasDerivAt_pd₁ hF x y)
      (((continuous_pd₁ hF).comp (Continuous.prodMk_left y)).intervalIntegrable _ _)]
    have := (hp 0 y).1
    rw [zero_add] at this
    rw [this, sub_self]
  simp [this]

section Rules

variable {F G : ℝ × ℝ → ℝ}

theorem pd₁_mul (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ℝ × ℝ) :
    pd₁ (fun y => F y * G y) x = pd₁ F x * G x + F x * pd₁ G x :=
  ((hasDerivAt_pd₁ hF x.1 x.2).mul (hasDerivAt_pd₁ hG x.1 x.2)).deriv

theorem pd₂_mul (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ℝ × ℝ) :
    pd₂ (fun y => F y * G y) x = pd₂ F x * G x + F x * pd₂ G x :=
  ((hasDerivAt_pd₂ hF x.1 x.2).mul (hasDerivAt_pd₂ hG x.1 x.2)).deriv

theorem pd₁_add (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ℝ × ℝ) :
    pd₁ (fun y => F y + G y) x = pd₁ F x + pd₁ G x :=
  ((hasDerivAt_pd₁ hF x.1 x.2).add (hasDerivAt_pd₁ hG x.1 x.2)).deriv

theorem pd₂_add (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ℝ × ℝ) :
    pd₂ (fun y => F y + G y) x = pd₂ F x + pd₂ G x :=
  ((hasDerivAt_pd₂ hF x.1 x.2).add (hasDerivAt_pd₂ hG x.1 x.2)).deriv

theorem pd₁_sub (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ℝ × ℝ) :
    pd₁ (fun y => F y - G y) x = pd₁ F x - pd₁ G x :=
  ((hasDerivAt_pd₁ hF x.1 x.2).sub (hasDerivAt_pd₁ hG x.1 x.2)).deriv

theorem pd₂_sub (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : ℝ × ℝ) :
    pd₂ (fun y => F y - G y) x = pd₂ F x - pd₂ G x :=
  ((hasDerivAt_pd₂ hF x.1 x.2).sub (hasDerivAt_pd₂ hG x.1 x.2)).deriv

end Rules

end MHD
