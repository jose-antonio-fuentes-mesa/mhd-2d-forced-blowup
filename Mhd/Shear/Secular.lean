/-
The unstable mode `γ`, `ϖ` of the shear layer, (7.1)-(7.2) of the paper, and the lower bound of the
coefficient `ς` of (7.4).
-/
import Mhd.Shear.Lower

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### The function `1/(U₀ - iμ)` -/

theorem contDiff_DG : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    (((1 - cut 1 (3 / 2) p.2 : ℝ)) : ℂ) / (((U0 p.2 : ℝ) : ℂ) - Complex.I * (p.1 : ℝ))) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨μ, θ⟩
  by_cases hθ : |θ| < 1
  · have ho : IsOpen {p : ℝ × ℝ | |p.2| < 1} := isOpen_lt continuous_snd.abs continuous_const
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hθ] with p hp
    rw [cut_eq_one (by norm_num) (by norm_num) (le_of_lt hp)]; simp
  · rw [not_lt] at hθ
    have hU : U0 θ ≠ 0 := by
      intro h
      have := U0_ge_abs hθ
      rw [h] at this; norm_num at this
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (((1 - cut 1 (3 / 2) p.2 : ℝ)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub (cut 1 (3 / 2)).contDiff).comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((U0 p.2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp U0.contDiff).comp contDiff_snd
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((U0 p.2 : ℝ) : ℂ) - Complex.I * ((p.1 : ℝ) : ℂ)) :=
      h2.sub (contDiff_const.mul h3)
    have h5 := (h1.contDiffAt (x := (μ, θ))).mul ((h4.contDiffAt (x := (μ, θ))).inv (den_ne hU))
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    exact div_eq_mul_inv _ _

def DG : SF (ℝ × ℝ) ℂ := ⟨_, contDiff_DG⟩

/-- A smooth function equal to `1/(U₀ - iμ)` if `|θ| ≥ 3/2`. -/
def Di (μ : ℝ) : SF ℝ ℂ := comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id) DG

theorem Di_apply (μ θ : ℝ) :
    Di μ θ = (((1 - cut 1 (3 / 2) θ : ℝ)) : ℂ) / (((U0 θ : ℝ) : ℂ) - Complex.I * μ) := rfl

theorem Di_eq {μ θ : ℝ} (h : 2 ≤ |θ|) : Di μ θ = (((U0 θ : ℝ) : ℂ) - Complex.I * μ)⁻¹ := by
  rw [Di_apply, cut_eq_zero (by norm_num) (by norm_num) (by linarith)]; simp

/-- `V^{(μ)} = v / (U₀ - iμ)`. -/
theorem Vp_eq_Di (μ : ℝ) : Vp μ = SF.ofReal vW * Di μ := by
  ext θ
  change Vp μ θ = ((vW θ : ℝ) : ℂ) * Di μ θ
  by_cases h : 2 ≤ |θ|
  · rw [Di_eq h, Vp_apply, div_eq_mul_inv]
  · have h' : |θ| ≤ 2 := (not_le.1 h).le
    rw [Vp_zero (Or.inl h'), vW_zero (Or.inl h')]; simp

/-- `(U₀ - iμ) · Di = 1` on the support of `v`. -/
theorem den_mul_Di {μ θ : ℝ} (h : 2 ≤ |θ|) : (((U0 θ : ℝ) : ℂ) - Complex.I * μ) * Di μ θ = 1 := by
  have hU : U0 θ ≠ 0 := fun h' => by have := U0_ge_abs' h; rw [h', abs_zero] at this; linarith
  rw [Di_eq h, mul_inv_cancel₀ (den_ne hU)]

/-! ### Reflections of functions of one variable -/

/-- `f(-θ)`. -/
def rfR {𝕜 : Type*} [RCLike 𝕜] : SF ℝ 𝕜 →+* SF ℝ 𝕜 := comp (fun θ => -θ) contDiff_neg

theorem rfR_apply {𝕜 : Type*} [RCLike 𝕜] (f : SF ℝ 𝕜) (θ : ℝ) : rfR f θ = f (-θ) := rfl

theorem d1_rfR {𝕜 : Type*} [RCLike 𝕜] (f : SF ℝ 𝕜) : d1 (rfR f) = -rfR (d1 f) := by
  ext θ
  have h2 := (f.hasDerivAt (-θ)).scomp θ (hasDerivAt_neg' θ)
  have h3 : deriv (⇑(rfR f)) θ = (-1 : ℝ) • d1 f (-θ) := h2.deriv
  rw [d1_apply, h3]
  change _ = -(d1 f (-θ))
  simp

theorem d1_conj (f : SF ℝ ℂ) : d1 (SF.conj f) = SF.conj (d1 f) := D_conj _ _

theorem qJ_symm (κ μ : ℝ) : SF.conj (rfR (qJ κ μ)) = qJ κ μ := by
  ext θ
  change (starRingEnd ℂ) (qJ κ μ (-θ)) = qJ κ μ θ
  rw [qJ_apply, qJ_apply, Vp_neg_theta, map_sub, Complex.conj_ofReal, Complex.conj_conj]

/-- If `y` is a solution, so is the conjugate of `y(-θ)`. -/
theorem conj_rfR_ode {κ μ : ℝ} {y : SF ℝ ℂ} (h : d1 (d1 y) = qJ κ μ * y) :
    d1 (d1 (SF.conj (rfR y))) = qJ κ μ * SF.conj (rfR y) := by
  rw [d1_conj, d1_rfR, map_neg, map_neg, d1_conj, d1_rfR, map_neg, neg_neg, h, map_mul, map_mul, qJ_symm]

/-! ### The mode -/

/-- **The mode** `γ`, normalised by `γ(0) = 1`. -/
def gam (μ : ℝ) : SF ℝ ℂ := yn (kap0 μ) μ
/-- The vorticity `ϖ = -V^{(μ)} γ` of the mode. -/
def vpi (μ : ℝ) : SF ℝ ℂ := -(Vp μ * gam μ)

/-- (7.2), first equation: `γ'' - κ₀² γ = ϖ`. -/
theorem gam_ode (μ : ℝ) : d1 (d1 (gam μ)) = const ((kap0 μ ^ 2 : ℝ) : ℂ) * gam μ + vpi μ := by
  rw [gam, yn_ode, vpi, qJ, gam]; ring

theorem vpi_zero {μ θ : ℝ} (h : |θ| ≤ 2 ∨ 3 ≤ |θ|) : vpi μ θ = 0 := by
  change -(Vp μ θ * gam μ θ) = 0
  rw [Vp_zero h]; simp

/-- (7.2), second equation: `h ϖ + iκ₀(U₀ ϖ - W₀' γ) = 0`, `h = μκ₀`. -/
theorem vpi_eq (μ θ : ℝ) : ((μ * kap0 μ : ℝ) : ℂ) * vpi μ θ + Complex.I * ((kap0 μ : ℝ) : ℂ) *
    (((U0 θ : ℝ) : ℂ) * vpi μ θ - ((d1 W0 θ : ℝ) : ℂ) * gam μ θ) = 0 := by
  by_cases h : 2 ≤ |θ|
  · have h1 := den_mul_Di (μ := μ) h
    have h2 : Vp μ θ = ((vW θ : ℝ) : ℂ) * Di μ θ := congrArg (fun F : SF ℝ ℂ => F θ) (Vp_eq_Di μ)
    have h3 : ((d1 W0 θ : ℝ) : ℂ) = -((vW θ : ℝ) : ℂ) := by rw [vW_apply]; push_cast; ring
    change _ * -(Vp μ θ * gam μ θ) + _ * (_ * -(Vp μ θ * gam μ θ) - _) = 0
    rw [h2, h3]
    push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(Complex.I * (kap0 μ : ℂ) * ((vW θ : ℝ) : ℂ) * gam μ θ)) * h1 +
      (-((μ : ℂ) * (kap0 μ : ℂ) * ((vW θ : ℝ) : ℂ) * Di μ θ * gam μ θ)) * hI
  · have h' : |θ| ≤ 2 := (not_le.1 h).le
    rw [vpi_zero (Or.inl h'), d1_W0_zero (Or.inl h')]; simp

/-- **The symmetry of the mode:** `γ(-θ)` is the conjugate of `γ(θ)`. -/
theorem gam_symm {μ : ℝ} (hF : Fw (kap0 μ) μ = 0) (hJ : Jo (kap0 μ) μ 0 ≠ 0) :
    SF.conj (rfR (gam μ)) = gam μ := by
  refine ode2_unique (conj_rfR_ode (yn_ode _ _)) (yn_ode _ _) (s₀ := 0) ?_ ?_
  · change (starRingEnd ℂ) (gam μ (-0)) = gam μ 0
    rw [neg_zero, gam, yn_zero hJ, map_one]
  · rw [d1_conj, d1_rfR]
    change (starRingEnd ℂ) (-(d1 (gam μ) (-0))) = d1 (gam μ) 0
    have h1 : (d1 (gam μ) 0).re = 0 := by rw [gam, re_d1_yn_zero hJ, hF, zero_div]
    rw [neg_zero, map_neg]
    apply Complex.ext
    · simp [h1]
    · simp

/-- **The coefficient `ς`** of (7.4): `∫ γϖ/(h + iκ₀U₀)`. -/
def sig (μ : ℝ) : ℂ := ∫ θ in (-3 : ℝ)..3, gam μ θ * vpi μ θ * (-Complex.I / ((kap0 μ : ℝ) : ℂ) * Di μ θ)

/-- **The lower bound of `ς`**, `|ς| ≥ cμ`. -/
theorem exists_sig_ge : ∃ c μ₅ : ℝ, 0 < c ∧ 0 < μ₅ ∧ μ₅ ≤ 1 ∧ ∀ μ, 0 < μ → μ ≤ μ₅ → c * μ ≤ ‖sig μ‖ := by
  obtain ⟨A, c, μ₂, h⟩ := exists_YnBounds kmax kmin_le_kmax
  obtain ⟨μ₁, hμ₁0, hμ₁1, hk0⟩ := exists_kap0
  have hc := h.c_pos
  have hA0 : 0 < A := by linarith [h.A_ge]
  have hkm := kmin_pos.trans_le kmin_le_kmax
  set m := min μ₁ (min μ₂ (c ^ 2 / (4 * A ^ 2))) with hm
  have hm0 : 0 < m := lt_min hμ₁0 (lt_min h.μ_pos (by positivity))
  refine ⟨2 / kmax * (c ^ 2 / 100), m, by positivity, hm0, (min_le_left _ _).trans hμ₁1, fun μ hμ hμm => ?_⟩
  have m1 : μ ≤ μ₁ := hμm.trans (min_le_left _ _)
  have m2 : μ ≤ μ₂ := hμm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : A ^ 2 * μ ≤ c ^ 2 / 4 := by
    calc A ^ 2 * μ ≤ A ^ 2 * (c ^ 2 / (4 * A ^ 2)) := by
          gcongr; exact hμm.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = c ^ 2 / 4 := by field_simp
  have hμ1 : μ ≤ 1 := m1.trans hμ₁1
  have ab1 : |μ| = μ := abs_of_pos hμ
  set κ := kap0 μ with hκ
  obtain ⟨k1, k2⟩ := kap0_mem μ
  have hκ0 : 0 < κ := kap0_pos μ
  have hF := Fw_kap0 (hk0 μ (by rw [ab1]; exact m1))
  have b1 : |μ| ≤ μ₂ := by rw [ab1]; exact m2
  have hsym := gam_symm hF (h.Jo_ne k1 k2 b1)
  -- the integrand
  set G : SF ℝ ℂ := gam μ * gam μ * (Vp μ * Di μ) with hG
  have hsig : sig μ = Complex.I / ((κ : ℝ) : ℂ) * ∫ θ in (-3 : ℝ)..3, G θ := by
    rw [sig, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change gam μ θ * -(Vp μ θ * gam μ θ) * (-Complex.I / (κ : ℂ) * Di μ θ) =
      Complex.I / (κ : ℂ) * (gam μ θ * gam μ θ * (Vp μ θ * Di μ θ))
    ring
  have hGsym : ∀ θ, G (-θ) = -(starRingEnd ℂ) (G θ) := by
    intro θ
    have g1 : gam μ (-θ) = (starRingEnd ℂ) (gam μ θ) := by
      have := congrArg (fun F : SF ℝ ℂ => F (-θ)) hsym
      change (starRingEnd ℂ) (gam μ (- -θ)) = gam μ (-θ) at this
      rw [← this, neg_neg]
    have g2 : Di μ (-θ) = -(starRingEnd ℂ) (Di μ θ) := by
      rw [Di_apply, Di_apply, cut_neg, U0_neg, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, ← div_neg]
      congr 1; ring
    change gam μ (-θ) * gam μ (-θ) * (Vp μ (-θ) * Di μ (-θ)) = -(starRingEnd ℂ) (gam μ θ * gam μ θ * (Vp μ θ * Di μ θ))
    rw [g1, g2, Vp_neg_theta]
    simp only [map_mul]; ring
  have hGint : ∀ a b, IntervalIntegrable (⇑G) volume a b := fun a b => G.continuous.intervalIntegrable _ _
  have himG := integral_d1
  have hsplit : ∫ θ in (-3 : ℝ)..3, G θ = ∫ θ in (0 : ℝ)..3, (2 * Complex.I) * (((G θ).im : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hGint (-3) 0) (hGint 0 3)]
    have e1 : ∫ θ in (-3 : ℝ)..0, G θ = ∫ θ in (0 : ℝ)..3, G (-θ) := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 3) (fun θ => G θ)
      rw [neg_zero] at this; exact this.symm
    have hGn : IntervalIntegrable (fun θ => G (-θ)) volume 0 3 :=
      (G.continuous.comp continuous_neg).intervalIntegrable _ _
    rw [e1, ← intervalIntegral.integral_add hGn (hGint 0 3)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hGsym]
    rw [neg_add_eq_sub, Complex.sub_conj]
    push_cast; ring
  -- the pointwise bound
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 3, 2 / μ * ((Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im)) +
      vW θ * (c ^ 2 / 100 * μ) ≤ (G θ).im := by
    intro θ hθ
    by_cases h2 : θ < 2
    · have hz : |θ| ≤ 2 := by rw [abs_of_nonneg hθ.1]; exact h2.le
      have : G θ = 0 := by
        change gam μ θ * gam μ θ * (Vp μ θ * Di μ θ) = 0
        rw [Vp_zero (Or.inl hz)]; ring
      rw [this, Vp_zero (Or.inl hz), vW_zero (Or.inl hz)]; simp
    · rw [not_lt] at h2
      have h2' : 2 ≤ |θ| := by rwa [abs_of_nonneg hθ.1]
      have hθ4 : |θ| ≤ 4 := by rw [abs_of_nonneg hθ.1]; linarith [hθ.2]
      have hu2 := two_le_U0 h2
      have hD : U0 θ ^ 2 + μ ^ 2 ≠ 0 := by positivity
      have hDc : ((U0 θ : ℝ) : ℂ) ^ 2 + (μ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hD
      have hden := den_ne (θ := θ) (μ := μ) (by linarith)
      have e1 : (((U0 θ : ℝ) : ℂ) - Complex.I * μ)⁻¹ =
          (((U0 θ : ℝ) : ℂ) + Complex.I * μ) / (((U0 θ : ℝ) : ℂ) ^ 2 + (μ : ℂ) ^ 2) := by
        rw [eq_div_iff hDc, inv_mul_eq_iff_eq_mul₀ hden]
        linear_combination ((μ : ℂ) ^ 2) * Complex.I_mul_I
      have e2 : G θ = (((vW θ / (U0 θ ^ 2 + μ ^ 2) ^ 2 : ℝ)) : ℂ) *
          ((((U0 θ : ℝ) : ℂ) + Complex.I * μ) * (((U0 θ : ℝ) : ℂ) + Complex.I * μ) * (gam μ θ * gam μ θ)) := by
        change gam μ θ * gam μ θ * (Vp μ θ * Di μ θ) = _
        rw [Vp_apply, Di_eq h2', div_eq_mul_inv, e1]
        push_cast; field_simp
      rw [e2, Complex.im_ofReal_mul, (Vp_re_im μ θ).2]
      have r1 := (Complex.abs_re_le_norm (gam μ θ)).trans (h.bound κ μ θ k1 k2 b1 hθ4).1
      have i1 := h.im κ μ θ k1 k2 b1 hθ4
      rw [ab1] at i1
      have hh := algC hu2 (U0_le hθ.1 hθ.2) (vW_nonneg hθ.1) hμ hμ1 hA0.le r1 i1 hc
        (h.re κ μ θ k1 k2 b1 h2 hθ.2) m3
      refine hh.trans (le_of_eq ?_)
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [div_mul_eq_mul_div]
      congr 1
      change vW θ * (2 * (U0 θ ^ 2 - μ ^ 2) * ((gam μ θ).re * (gam μ θ).im) +
        2 * U0 θ * μ * ((gam μ θ).re ^ 2 - (gam μ θ).im ^ 2)) = _
      ring
  -- integration
  have cV : Continuous fun θ => (Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im) :=
    (Complex.continuous_im.comp (Vp μ).continuous).mul
      ((Complex.continuous_re.comp (gam μ).continuous).mul (Complex.continuous_im.comp (gam μ).continuous))
  have cG : Continuous fun θ => (G θ).im := Complex.continuous_im.comp G.continuous
  have i1 : IntervalIntegrable (fun θ => 2 / μ * ((Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im))) volume 0 3 :=
    (continuous_const.mul cV).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => vW θ * (c ^ 2 / 100 * μ)) volume 0 3 :=
    (vW.continuous.mul continuous_const).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 3) (i1.add i2)
    (cG.intervalIntegrable _ _) hpt
  have hsum : ∫ θ in (0 : ℝ)..3, (2 / μ * ((Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im)) +
      vW θ * (c ^ 2 / 100 * μ)) = 2 / μ * (∫ θ in (0 : ℝ)..3, (Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im)) +
      c ^ 2 / 100 * μ := by
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, integral_const_vW]
  have hint' : ∫ θ in (0 : ℝ)..3, (2 / μ * ((Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im)) +
      vW θ * (c ^ 2 / 100 * μ)) ≤ ∫ θ in (0 : ℝ)..3, (G θ).im := hint
  rw [hsum] at hint'
  have hp := h.im_int k1 k2 b1
  have hp' : 0 ≤ 2 / μ * ∫ θ in (0 : ℝ)..3, (Vp μ θ).im * ((gam μ θ).re * (gam μ θ).im) :=
    mul_nonneg (by positivity) hp
  have hfin : c ^ 2 / 100 * μ ≤ ∫ θ in (0 : ℝ)..3, (G θ).im := by linarith
  -- the norm
  have hcast : ∫ θ in (0 : ℝ)..3, (2 * Complex.I) * (((G θ).im : ℝ) : ℂ) =
      (2 * Complex.I) * (((∫ θ in (0 : ℝ)..3, (G θ).im) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hsig, hsplit, hcast, norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hκ0,
    abs_of_nonneg ((by positivity : 0 ≤ c ^ 2 / 100 * μ).trans hfin)]
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2n, mul_one]
  have hk : 1 / kmax ≤ 1 / κ := one_div_le_one_div_of_le hκ0 k2
  calc 2 / kmax * (c ^ 2 / 100) * μ = 1 / kmax * (2 * (c ^ 2 / 100 * μ)) := by ring
    _ ≤ 1 / κ * (2 * ∫ θ in (0 : ℝ)..3, (G θ).im) := by gcongr

end MHD
