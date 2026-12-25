/-
Section 7.1 of the paper: the functions `U₀`, `W₀'` and the potential `V^{(μ)} = -W₀'/(U₀ - iμ)`.
-/
import Mhd.Shear.Gronwall

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### The functions `U₀` and `W₀'` -/

/-- `v = -W₀'`. -/
def vW : SF ℝ ℝ := -d1 W0

theorem vW_apply (θ : ℝ) : vW θ = -d1 W0 θ := rfl

theorem d1_W0_zero {θ : ℝ} (h : |θ| ≤ 2 ∨ 3 ≤ |θ|) : d1 W0 θ = 0 := by
  rw [d1_apply]
  rcases h with h | h
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => ?_)
    rw [W0_one h]; exact W0_le_one x
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
    rw [W0_zero h]; exact W0_nonneg x

theorem vW_zero {θ : ℝ} (h : |θ| ≤ 2 ∨ 3 ≤ |θ|) : vW θ = 0 := by rw [vW_apply, d1_W0_zero h, neg_zero]

theorem d1_stF_nonneg (x : ℝ) : 0 ≤ d1 stF x := by
  rw [d1_apply]; exact Real.smoothTransition.monotone.deriv_nonneg

/-- `W₀' ≤ 0` for `θ ≥ 0`. -/
theorem vW_nonneg {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ vW θ := by
  have h1 : HasDerivAt (fun s : ℝ => ((3 : ℝ) ^ 2 - s ^ 2) / (3 ^ 2 - 2 ^ 2)) (-(2 * θ) / (3 ^ 2 - 2 ^ 2)) θ := by
    have := ((hasDerivAt_pow 2 θ).const_sub ((3 : ℝ) ^ 2)).div_const ((3 : ℝ) ^ 2 - 2 ^ 2)
    simpa using this
  have h2 := (stF.hasDerivAt (((3 : ℝ) ^ 2 - θ ^ 2) / (3 ^ 2 - 2 ^ 2))).scomp θ h1
  have h3 : d1 W0 θ = (-(2 * θ) / (3 ^ 2 - 2 ^ 2)) • d1 stF (((3 : ℝ) ^ 2 - θ ^ 2) / (3 ^ 2 - 2 ^ 2)) := by
    rw [d1_apply]; exact h2.deriv
  rw [vW_apply, h3, smul_eq_mul]
  have h4 := d1_stF_nonneg (((3 : ℝ) ^ 2 - θ ^ 2) / (3 ^ 2 - 2 ^ 2))
  have h5 : -(2 * θ) / ((3 : ℝ) ^ 2 - 2 ^ 2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> [linarith; norm_num]
  nlinarith

theorem d1_W0_neg (θ : ℝ) : d1 W0 (-θ) = -d1 W0 θ := by
  have h1 : (fun s : ℝ => W0 (-s)) = ⇑W0 := funext W0_neg
  have h2 := (W0.hasDerivAt (-θ)).scomp θ (hasDerivAt_neg' θ)
  have h3 : deriv (fun s : ℝ => W0 (-s)) θ = (-1 : ℝ) • d1 W0 (-θ) := h2.deriv
  rw [h1, ← d1_apply] at h3
  rw [h3]; simp

theorem U0_zero : U0 0 = 0 := primR_zero _

theorem hasDerivAt_U0 (θ : ℝ) : HasDerivAt (⇑U0) (W0 θ) θ := by
  have := U0.hasDerivAt θ; rwa [d1_U0] at this

theorem U0_mono : Monotone (⇑U0) :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_U0 fun θ => W0_nonneg θ

theorem U0_nonneg {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ U0 θ := by rw [← U0_zero]; exact U0_mono h

theorem U0_eq {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2) : U0 θ = θ := by
  change (∫ s in (0 : ℝ)..θ, W0 s) = θ
  have : ∫ s in (0 : ℝ)..θ, W0 s = ∫ _ in (0 : ℝ)..θ, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h0] at hs
    exact W0_one (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
  rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

theorem two_le_U0 {θ : ℝ} (h : 2 ≤ θ) : 2 ≤ U0 θ := by
  have := U0_mono h
  rwa [U0_eq (by norm_num) le_rfl] at this

theorem U0_le {θ : ℝ} (h0 : 0 ≤ θ) (h3 : θ ≤ 3) : U0 θ ≤ 3 := by
  have := abs_U0_le θ
  rw [abs_of_nonneg h0] at this
  exact (le_abs_self _).trans (this.trans h3)

theorem U0_ge_abs {θ : ℝ} (h : 1 ≤ |θ|) : 1 ≤ |U0 θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have := U0_mono h
    rw [U0_eq zero_le_one (by norm_num)] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at h
    have := U0_mono h
    rw [U0_eq zero_le_one (by norm_num), U0_neg] at this
    exact this.trans (neg_le_abs _)

theorem U0_ge_abs' {θ : ℝ} (h : 2 ≤ |θ|) : 2 ≤ |U0 θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact (two_le_U0 h).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at h
    have := two_le_U0 h
    rw [U0_neg] at this
    exact this.trans (neg_le_abs _)

/-- The area of `v` on `[2, 3]` is `1`. -/
theorem integral_vW : ∫ θ in (0 : ℝ)..3, vW θ = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 3) (f := fun θ => -W0 θ)
    (f' := fun θ => vW θ) (fun θ _ => (W0.hasDerivAt θ).neg) (vW.continuous.intervalIntegrable _ _)
  rw [h, W0_zero (by norm_num), W0_one (by norm_num)]; norm_num

/-! ### The potential -/

theorem den_ne {θ μ : ℝ} (h : U0 θ ≠ 0) : ((U0 θ : ℝ) : ℂ) - Complex.I * μ ≠ 0 := by
  intro h'
  have := congrArg Complex.re h'
  simp at this
  exact h this

theorem contDiff_VG :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((vW p.2 : ℝ) : ℂ) / (((U0 p.2 : ℝ) : ℂ) - Complex.I * (p.1 : ℝ))) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨μ, θ⟩
  by_cases hθ : |θ| < 2
  · have ho : IsOpen {p : ℝ × ℝ | |p.2| < 2} := isOpen_lt continuous_snd.abs continuous_const
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hθ] with p hp
    rw [vW_zero (Or.inl (le_of_lt hp))]; simp
  · rw [not_lt] at hθ
    have hU : U0 θ ≠ 0 := by
      intro h
      have := U0_ge_abs (θ := θ) (by linarith)
      rw [h] at this; norm_num at this
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((vW p.2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp vW.contDiff).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((U0 p.2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp U0.contDiff).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((U0 p.2 : ℝ) : ℂ) - Complex.I * ((p.1 : ℝ) : ℂ)) :=
      h2.sub (contDiff_const.mul h3)
    have h5 := (h1.contDiffAt (x := (μ, θ))).mul ((h4.contDiffAt (x := (μ, θ))).inv (den_ne hU))
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    exact div_eq_mul_inv _ _

/-- The potential as a function of `(μ, θ)`. -/
def VG : SF (ℝ × ℝ) ℂ := ⟨_, contDiff_VG⟩

/-- **The potential** `V^{(μ)} = -W₀'/(U₀ - iμ)`. -/
def Vp (μ : ℝ) : SF ℝ ℂ := comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id) VG

theorem Vp_apply (μ θ : ℝ) : Vp μ θ = ((vW θ : ℝ) : ℂ) / (((U0 θ : ℝ) : ℂ) - Complex.I * μ) := rfl

theorem itd_Vp (μ : ℝ) (n : ℕ) (θ : ℝ) : itd n (Vp μ) θ = ((fun F : SF (ℝ × ℝ) ℂ => D (0, 1) F)^[n] VG) (μ, θ) := by
  have key : ∀ F : SF (ℝ × ℝ) ℂ, d1 (comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id) F) =
      comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id) (D (0, 1) F) := by
    intro F
    ext θ
    rw [d1, D_comp_apply, comp_apply, D_apply]
    congr 1
    have : HasFDerivAt (fun θ : ℝ => (μ, θ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) θ := hasFDerivAt_prodMk_right μ θ
    rw [this.fderiv]; rfl
  have h : itd n (Vp μ) = comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id)
      ((fun F : SF (ℝ × ℝ) ℂ => D (0, 1) F)^[n] VG) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [itd_succ, ih, key, Function.iterate_succ_apply']
  rw [h]; rfl

theorem Vp_zero {μ θ : ℝ} (h : |θ| ≤ 2 ∨ 3 ≤ |θ|) : Vp μ θ = 0 := by rw [Vp_apply, vW_zero h]; simp

/-- The derivatives of the potential are bounded uniformly for `|μ| ≤ 1`. -/
theorem exists_bound_Vp (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ θ, |μ| ≤ 1 → ‖itd n (Vp μ) θ‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-3 : ℝ)) (b := 3))).exists_bound_of_continuousOn
    ((fun F : SF (ℝ × ℝ) ℂ => D (0, 1) F)^[n] VG).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun μ θ hμ => ?_⟩
  by_cases hθ : |θ| ≤ 3
  · rw [itd_Vp]
    exact (hB (μ, θ) ⟨abs_le.1 hμ, abs_le.1 hθ⟩).trans (le_max_left _ _)
  · rw [not_le] at hθ
    have ho : IsOpen {y : ℝ | 3 < |y|} := isOpen_lt continuous_const continuous_abs
    have e : ⇑(Vp μ) =ᶠ[𝓝 θ] ⇑(const 0 : SF ℝ ℂ) := by
      filter_upwards [ho.mem_nhds hθ] with y hy
      exact Vp_zero (Or.inr (le_of_lt hy))
    rw [(itd_congr e n).eq_of_nhds]
    have : itd n (const 0 : SF ℝ ℂ) θ = 0 := by
      cases n with
      | zero => rfl
      | succ n => rw [itd_const_succ]; rfl
    rw [this, norm_zero]; exact le_max_right _ _

/-- The bound of `W₀'`. -/
theorem exists_bound_vW : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, |vW θ| ≤ B := by
  obtain ⟨B, h0, hB⟩ := exists_bound_W0 1
  refine ⟨B, h0, fun θ => ?_⟩
  rw [vW_apply, abs_neg]; exact hB θ

theorem norm_den_ge (θ μ : ℝ) : |U0 θ| ≤ ‖((U0 θ : ℝ) : ℂ) - Complex.I * μ‖ := by
  have h := Complex.abs_re_le_norm (((U0 θ : ℝ) : ℂ) - Complex.I * μ)
  simpa using h

/-- The potential depends on `μ` in a Lipschitz way. -/
theorem norm_Vp_sub_le {B : ℝ} (hB : ∀ θ, |vW θ| ≤ B) (μ ν θ : ℝ) :
    ‖Vp μ θ - Vp ν θ‖ ≤ B * |μ - ν| := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  by_cases h : |θ| ≤ 2
  · rw [Vp_zero (Or.inl h), Vp_zero (Or.inl h), sub_zero, norm_zero]; positivity
  · rw [not_le] at h
    have hU := U0_ge_abs' h.le
    have hU0 : U0 θ ≠ 0 := by intro h'; rw [h', abs_zero] at hU; linarith
    have h1 := norm_den_ge θ μ
    have h2 := norm_den_ge θ ν
    have e : Vp μ θ - Vp ν θ = ((vW θ : ℝ) : ℂ) * (Complex.I * ((μ - ν : ℝ) : ℂ)) /
        ((((U0 θ : ℝ) : ℂ) - Complex.I * μ) * (((U0 θ : ℝ) : ℂ) - Complex.I * ν)) := by
      rw [Vp_apply, Vp_apply, div_sub_div _ _ (den_ne hU0) (den_ne hU0)]
      congr 1; push_cast; ring
    rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (div_le_self (by positivity) ?_).trans ?_
    · nlinarith [norm_nonneg (((U0 θ : ℝ) : ℂ) - Complex.I * μ)]
    · gcongr; exact hB θ

/-- `V^{(μ)}(-θ)` is the conjugate of `V^{(μ)}(θ)`. -/
theorem Vp_neg_theta (μ θ : ℝ) : Vp μ (-θ) = (starRingEnd ℂ) (Vp μ θ) := by
  have hv : vW (-θ) = -vW θ := by rw [vW_apply, vW_apply, d1_W0_neg]
  rw [Vp_apply, Vp_apply, hv, U0_neg, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_neg]
  rw [show -((U0 θ : ℝ) : ℂ) - Complex.I * μ = -(((U0 θ : ℝ) : ℂ) - -Complex.I * μ) by ring, neg_div_neg_eq]

theorem Vp_neg_mu (μ : ℝ) : Vp (-μ) = SF.conj (Vp μ) := by
  ext θ
  rw [conj_apply, Vp_apply, Vp_apply, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1; ring

/-- Real and imaginary parts. -/
theorem Vp_re_im (μ θ : ℝ) : (Vp μ θ).re = vW θ * U0 θ / (U0 θ ^ 2 + μ ^ 2) ∧
    (Vp μ θ).im = vW θ * μ / (U0 θ ^ 2 + μ ^ 2) := by
  have e : Complex.normSq (((U0 θ : ℝ) : ℂ) - Complex.I * μ) = U0 θ ^ 2 + μ ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [Vp_apply, Complex.div_re, Complex.div_im, e]
  constructor
  · simp
  · simp
    ring

end MHD
