/-
An inequality of Hardy type for the potential `V₀ = -U₀''/U₀`, and its consequence for the imaginary part
of the solutions of `y'' = (κ² - V^{(ν)}) y`.
-/
import Mhd.Shear.Jost

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem intervalIntegrable_SF (f : SF ℝ ℝ) (a b : ℝ) : IntervalIntegrable (⇑f) volume a b :=
  f.continuous.intervalIntegrable _ _

theorem hardy_cont (b : SF ℝ ℝ) : Continuous fun θ => d1 b θ ^ 2 - V0r θ * b θ ^ 2 :=
  ((d1 b).continuous.pow 2).sub (V0r.continuous.mul (b.continuous.pow 2))

theorem hardy_left {b : SF ℝ ℝ} (h0 : b 0 = 0) :
    b 2 ^ 2 / 2 ≤ ∫ θ in (0 : ℝ)..2, (d1 b θ ^ 2 - V0r θ * b θ ^ 2) := by
  have e1 : ∫ θ in (0 : ℝ)..2, (d1 b θ ^ 2 - V0r θ * b θ ^ 2) = ∫ θ in (0 : ℝ)..2, d1 b θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by norm_num)] at hθ
    have : V0r θ = 0 := by
      rw [V0r_apply, vW_zero (Or.inl (by rw [abs_of_nonneg hθ.1]; exact hθ.2)), zero_div]
    simp only [this, zero_mul, sub_zero]
  have e2 : ∫ θ in (0 : ℝ)..2, d1 b θ = b 2 := by rw [integral_d1, h0, sub_zero]
  have e3 : 0 ≤ ∫ θ in (0 : ℝ)..2, (d1 b θ - b 2 / 2) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun θ _ => sq_nonneg _
  have hi1 : IntervalIntegrable (fun θ => d1 b θ ^ 2) volume 0 2 :=
    ((d1 b).continuous.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => b 2 * d1 b θ) volume 0 2 :=
    (continuous_const.mul (d1 b).continuous).intervalIntegrable _ _
  have e4 : ∫ θ in (0 : ℝ)..2, (d1 b θ - b 2 / 2) ^ 2 =
      (∫ θ in (0 : ℝ)..2, d1 b θ ^ 2) - b 2 * (∫ θ in (0 : ℝ)..2, d1 b θ) + b 2 ^ 2 / 2 := by
    have e : (fun θ => (d1 b θ - b 2 / 2) ^ 2) = fun θ => (d1 b θ ^ 2 - b 2 * d1 b θ) + b 2 ^ 2 / 4 := by
      funext θ; ring
    rw [e, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [e1]
  rw [e4, e2] at e3
  nlinarith

/-- The derivative of `b² W₀/U₀` on `[2, 3]`. -/
def hdF (b : SF ℝ ℝ) (θ : ℝ) : ℝ :=
  ((d1 b θ * b θ + b θ * d1 b θ) * W0 θ + b θ * b θ * d1 W0 θ) / U0 θ -
    (b θ * b θ * W0 θ) * W0 θ / (U0 θ * U0 θ)

theorem hasDerivAt_hdF (b : SF ℝ ℝ) {θ : ℝ} (hU : U0 θ ≠ 0) :
    HasDerivAt (fun θ => b θ * b θ * W0 θ / U0 θ) (hdF b θ) θ := by
  have a0 : HasDerivAt (fun θ => b θ * b θ) (d1 b θ * b θ + b θ * d1 b θ) θ :=
    (b.hasDerivAt θ).mul (b.hasDerivAt θ)
  have a1 : HasDerivAt (fun θ => b θ * b θ * W0 θ)
      ((d1 b θ * b θ + b θ * d1 b θ) * W0 θ + b θ * b θ * d1 W0 θ) θ := a0.mul (W0.hasDerivAt θ)
  have a2 : HasDerivAt (fun θ => b θ * b θ * W0 θ / U0 θ)
      ((((d1 b θ * b θ + b θ * d1 b θ) * W0 θ + b θ * b θ * d1 W0 θ) * U0 θ -
        b θ * b θ * W0 θ * W0 θ) / U0 θ ^ 2) θ := a1.div (hasDerivAt_U0 θ) hU
  refine a2.congr_deriv ?_
  rw [hdF]; field_simp

theorem continuousOn_hdF (b : SF ℝ ℝ) : ContinuousOn (hdF b) (Icc 2 3) := by
  have hUne : ∀ θ ∈ Icc (2 : ℝ) 3, U0 θ ≠ 0 := fun θ hθ => by linarith [two_le_U0 hθ.1]
  have c1 := b.continuous
  have c2 := (d1 b).continuous
  have c3 := W0.continuous
  have c4 := (d1 W0).continuous
  have c5 := U0.continuous
  have n1 : Continuous fun θ => (d1 b θ * b θ + b θ * d1 b θ) * W0 θ + b θ * b θ * d1 W0 θ :=
    (((c2.mul c1).add (c1.mul c2)).mul c3).add ((c1.mul c1).mul c4)
  have n2 : Continuous fun θ => (b θ * b θ * W0 θ) * W0 θ := ((c1.mul c1).mul c3).mul c3
  exact (n1.continuousOn.div c5.continuousOn hUne).sub
    (n2.continuousOn.div (c5.mul c5).continuousOn fun θ hθ => mul_ne_zero (hUne θ hθ) (hUne θ hθ))

theorem hardy_right (b : SF ℝ ℝ) :
    -(b 2 ^ 2 / 2) ≤ ∫ θ in (2 : ℝ)..3, (d1 b θ ^ 2 - V0r θ * b θ ^ 2) := by
  have hUne : ∀ θ ∈ Icc (2 : ℝ) 3, U0 θ ≠ 0 := fun θ hθ => by linarith [two_le_U0 hθ.1]
  have hint : IntervalIntegrable (hdF b) volume 2 3 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]; exact continuousOn_hdF b
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 2) (b := 3)
    (f := fun θ => b θ * b θ * W0 θ / U0 θ) (f' := hdF b)
    (fun θ hθ => hasDerivAt_hdF b (hUne θ (by rwa [uIcc_of_le (by norm_num)] at hθ))) hint
  rw [W0_zero (by norm_num), W0_one (by norm_num), U0_eq (by norm_num) le_rfl] at e1
  have e2 : -(b 2 ^ 2 / 2) = ∫ θ in (2 : ℝ)..3, hdF b θ := by rw [e1]; ring
  rw [e2]
  refine intervalIntegral.integral_mono_on (by norm_num) hint ((hardy_cont b).intervalIntegrable _ _)
    fun θ hθ => ?_
  have hU := hUne θ hθ
  have hv := V0r_mul_U0 θ
  rw [vW_apply] at hv
  have e3 : V0r θ = -d1 W0 θ / U0 θ := by rw [eq_div_iff hU]; exact hv
  have e4 : (d1 b θ ^ 2 - V0r θ * b θ ^ 2) - hdF b θ = (d1 b θ - W0 θ / U0 θ * b θ) ^ 2 := by
    rw [e3, hdF]; field_simp; ring
  linarith [sq_nonneg (d1 b θ - W0 θ / U0 θ * b θ)]

/-- **Hardy inequality:** `∫₀³ (b'² - V₀ b²) ≥ 0` if `b(0) = 0`. -/
theorem hardy {b : SF ℝ ℝ} (h0 : b 0 = 0) : 0 ≤ ∫ θ in (0 : ℝ)..3, (d1 b θ ^ 2 - V0r θ * b θ ^ 2) := by
  have hc := hardy_cont b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  linarith [hardy_left h0, hardy_right b]

/-- The imaginary part of a complex function of one variable. -/
def imF (y : SF ℝ ℂ) : SF ℝ ℝ := re (const (-Complex.I) * y)

theorem imF_apply (y : SF ℝ ℂ) (θ : ℝ) : imF y θ = (y θ).im := by
  change (-Complex.I * y θ).re = _
  simp

theorem d1_imF (y : SF ℝ ℂ) : d1 (imF y) = imF (d1 y) := by
  have h : ∀ f : SF ℝ ℂ, d1 (re f) = re (d1 f) := fun f => D_re _ _
  rw [imF, h, imF, d1, D_mul, D_const, mul_zero, add_zero]

/-- **The sign of the imaginary part.** If `y'' = (κ² - V^{(ν)}) y`, `Im y(0) = 0` and `y'(3) = -κ y(3)`,
then `∫₀³ Im V^{(ν)} Re y Im y ≥ 0`. -/
theorem im_nonneg {y : SF ℝ ℂ} {κ ν : ℝ} (hκ : 0 < κ) (hy : d1 (d1 y) = qJ κ ν * y) (h0 : (y 0).im = 0)
    (h3 : d1 y 3 = ((-κ : ℝ) : ℂ) * y 3) :
    0 ≤ ∫ θ in (0 : ℝ)..3, (Vp ν θ).im * ((y θ).re * (y θ).im) := by
  set b := imF y with hb
  have hbv : ∀ θ, b θ = (y θ).im := imF_apply y
  have hb' : ∀ θ, d1 b θ = (d1 y θ).im := fun θ => by rw [hb, d1_imF, imF_apply]
  have hb'' : ∀ θ, d1 (d1 b) θ = (κ ^ 2 - (Vp ν θ).re) * b θ - (Vp ν θ).im * (y θ).re := by
    intro θ
    rw [hb, d1_imF, d1_imF, imF_apply, hy, imF_apply]
    change (qJ κ ν θ * y θ).im = _
    rw [qJ_apply, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 := integral_d1 (b * d1 b) 0 3
  have e1 : ∀ θ, d1 (b * d1 b) θ = d1 b θ ^ 2 + b θ * d1 (d1 b) θ := fun θ => by
    rw [d1_mul]
    change b θ * d1 (d1 b) θ + d1 b θ * d1 b θ = _
    ring
  have hb3 : d1 b 3 = -κ * b 3 := by rw [hb', hbv, h3, Complex.im_ofReal_mul]
  have e2 : (b * d1 b) 3 - (b * d1 b) 0 = -κ * b 3 ^ 2 := by
    change b 3 * d1 b 3 - b 0 * d1 b 0 = _
    rw [hb3, hbv 0, h0]; ring
  rw [e2] at h1
  simp only [e1] at h1
  -- the pointwise comparison
  have hVim : Continuous fun θ => (Vp ν θ).im * ((y θ).re * (y θ).im) :=
    (Complex.continuous_im.comp (Vp ν).continuous).mul
      ((Complex.continuous_re.comp y.continuous).mul (Complex.continuous_im.comp y.continuous))
  have hc1 : Continuous fun θ => d1 b θ ^ 2 - V0r θ * b θ ^ 2 :=
    ((d1 b).continuous.pow 2).sub (V0r.continuous.mul (b.continuous.pow 2))
  have hc2 : Continuous fun θ => d1 b θ ^ 2 + b θ * d1 (d1 b) θ :=
    ((d1 b).continuous.pow 2).add (b.continuous.mul (d1 (d1 b)).continuous)
  have h2 : ∫ θ in (0 : ℝ)..3, (d1 b θ ^ 2 - V0r θ * b θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..3, ((d1 b θ ^ 2 + b θ * d1 (d1 b) θ) + (Vp ν θ).im * ((y θ).re * (y θ).im)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
      ((hc2.add hVim).intervalIntegrable _ _) fun θ hθ => ?_
    have hr : (Vp ν θ).re ≤ V0r θ := by
      rw [(Vp_re_im ν θ).1, V0r_apply]
      have hv := vW_nonneg hθ.1
      have hU := U0_nonneg hθ.1
      rcases eq_or_lt_of_le hU with h | h
      · rw [← h]; simp
      · rw [div_le_div_iff₀ (by positivity) h]
        nlinarith [mul_nonneg hv (sq_nonneg ν)]
    rw [hb'', ← hbv]
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (sq_nonneg (b θ)), mul_nonneg (sq_nonneg κ) (sq_nonneg (b θ))]
  rw [intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hVim.intervalIntegrable _ _), h1] at h2
  have h4 := hardy (b := b) (by rw [hbv, h0])
  nlinarith [mul_nonneg hκ.le (sq_nonneg (b 3))]

end MHD
