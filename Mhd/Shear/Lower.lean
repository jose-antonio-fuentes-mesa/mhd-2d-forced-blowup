/-
Lower bounds for the Wronskian (in the place of Lemma 7.3 of the paper): of order one if `κ ≥ 2 κ_min`, and of order `μ²`
at the points `(κ₀(μ), jμ)` with `j ≥ 2`.
-/
import Mhd.Shear.Mode
import Mhd.Shear.LowerAlgebra

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- **The Wronskian for the wavenumbers `|ℓ| ≥ 2`.** -/
theorem Fw_le_of_two (K : ℝ) (hK : 2 * kmin ≤ K) : ∃ c μ₄ : ℝ, 0 < c ∧ 0 < μ₄ ∧ μ₄ ≤ 1 ∧
    ∀ κ μ, 2 * kmin ≤ κ → κ ≤ K → |μ| ≤ μ₄ → Fw κ μ ≤ -c := by
  have hk := kmin_pos
  obtain ⟨A, hA, hL⟩ := exists_Fw_lip K (by linarith)
  set κ₁ := 2 * kmin with hκ₁
  have hκ₁0 : 0 < κ₁ := by linarith
  have hκ₁c : kappac < κ₁ := by have := kappac_pos; rw [hκ₁, kmin]; linarith
  have p1 := Jr_pos hκ₁0 le_rfl (by norm_num : (0 : ℝ) ≤ 3)
  have n1 := d1_Jr_neg hκ₁c
  set c₀ := -(d1 (Jr κ₁) 0 / Jr κ₁ 0) with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀, neg_pos]; exact div_neg_of_neg_of_pos n1 p1
  set c := c₀ * (2 * κ₁) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have h0 : ∀ κ, κ₁ ≤ κ → Fw κ 0 ≤ -c := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ₁0.trans_le hκ
    have p2 := Jr_pos hκ0 le_rfl (by norm_num : (0 : ℝ) ≤ 3)
    have h1 : d1 (Jr κ) 0 * Jr κ₁ 0 ≤ d1 (Jr κ₁) 0 * Jr κ 0 := by
      rcases eq_or_lt_of_le hκ with h | h
      · rw [h]
      · exact (Jr_ratio_strictAnti hκ₁0 h).le
    have h2 : d1 (Jr κ) 0 ≤ -c₀ * Jr κ 0 := by
      rw [hc₀, neg_neg, div_mul_eq_mul_div, le_div_iff₀ p1]; exact h1
    have h3 := Jr_zero_ge hκ0
    have h4 : 2 * κ₁ ≤ Jr κ 0 := by linarith
    rw [Fw_zero]
    calc Jr κ 0 * d1 (Jr κ) 0 ≤ Jr κ 0 * (-c₀ * Jr κ 0) := by gcongr
      _ = -(c₀ * Jr κ 0 ^ 2) := by ring
      _ ≤ -(c₀ * (2 * κ₁) ^ 2) := by gcongr
  refine ⟨c / 2, min 1 (c / (2 * A)), by positivity, lt_min one_pos (by positivity), min_le_left _ _,
    fun κ μ h1 h2 h3 => ?_⟩
  have hab : |κ| ≤ K := by rwa [abs_of_nonneg (by linarith)]
  have h4 := hL κ κ μ 0 hab hab (h3.trans (min_le_left _ _)) (by norm_num)
  rw [sub_self, abs_zero, zero_add, sub_zero] at h4
  have h5 : A * |μ| ≤ c / 2 := by
    calc A * |μ| ≤ A * (c / (2 * A)) := by gcongr; exact h3.trans (min_le_right _ _)
      _ = c / 2 := by field_simp
  have h6 := abs_le.1 (h4.trans h5)
  linarith [h0 κ h1, h6.2]

theorem integral_comb {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (x y a b : ℝ) : ∫ θ in a..b, (f θ - x * g θ - y * h θ) =
      (∫ θ in a..b, f θ) - x * (∫ θ in a..b, g θ) - y * ∫ θ in a..b, h θ := by
  have i1 : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => x * g θ) volume a b := (continuous_const.mul hg).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => y * h θ) volume a b := (continuous_const.mul hh).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ => f θ - x * g θ) volume a b := i1.sub i2
  rw [intervalIntegral.integral_sub i4 i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem integral_const_vW (c : ℝ) : ∫ θ in (0 : ℝ)..3, vW θ * c = c := by
  rw [intervalIntegral.integral_mul_const, integral_vW, one_mul]

/-- **The Wronskian at the resonant wavenumbers with `j ≥ 2`:** it is at least of order `μ²`. -/
theorem Fw_le_resonant (j : ℕ) (hj : 2 ≤ j) : ∃ c μ₃ : ℝ, 0 < c ∧ 0 < μ₃ ∧ μ₃ ≤ 1 ∧
    ∀ μ, 0 < μ → μ ≤ μ₃ → Fw (kap0 μ) (j * μ) ≤ -(c * μ ^ 2) := by
  obtain ⟨A, c, μ₂, h⟩ := exists_YnBounds kmax kmin_le_kmax
  obtain ⟨μ₁, hμ₁0, hμ₁1, hk0⟩ := exists_kap0
  have hc := h.c_pos
  have hA0 : 0 < A := by linarith [h.A_ge]
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  set m := min μ₁ (min (μ₂ / j) (min (1 / j) (c ^ 2 / (100 * A ^ 2 * j ^ 3)))) with hm
  have hm0 : 0 < m := lt_min hμ₁0 (lt_min (div_pos h.μ_pos hj0) (lt_min (by positivity) (by positivity)))
  refine ⟨c ^ 2 * (c ^ 2 / 100), m, by positivity, hm0, (min_le_left _ _).trans hμ₁1, fun μ hμ hμm => ?_⟩
  have m1 : μ ≤ μ₁ := hμm.trans (min_le_left _ _)
  have m2 : j * μ ≤ μ₂ := by
    have := hμm.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hj0, mul_comm] at this
  have m3 : j * μ ≤ 1 := by
    have := hμm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [le_div_iff₀ hj0, mul_comm] at this
  have m4 : A ^ 2 * j ^ 3 * μ ≤ c ^ 2 / 100 := by
    have := hμm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc A ^ 2 * j ^ 3 * μ ≤ A ^ 2 * j ^ 3 * (c ^ 2 / (100 * A ^ 2 * j ^ 3)) := by gcongr
      _ = c ^ 2 / 100 := by field_simp
  have hμ1 : μ ≤ 1 := by nlinarith
  have hsm : A ^ 2 * j * μ ^ 2 ≤ c ^ 2 / 2 := by
    have h1 : A ^ 2 * j * μ ^ 2 ≤ A ^ 2 * j ^ 3 * μ := by
      have h2 : (j : ℝ) * μ ^ 2 ≤ j ^ 3 * μ := by
        have h3 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have h4 : μ ^ 2 ≤ μ := by nlinarith
        calc (j : ℝ) * μ ^ 2 ≤ j * μ := by gcongr
          _ ≤ (j * μ) * (j : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) h3
          _ = _ := by ring
      calc A ^ 2 * j * μ ^ 2 = A ^ 2 * (j * μ ^ 2) := by ring
        _ ≤ A ^ 2 * (j ^ 3 * μ) := by gcongr
        _ = _ := by ring
    have : 0 ≤ c ^ 2 := sq_nonneg c
    linarith
  set κ := kap0 μ with hκ
  obtain ⟨k1, k2⟩ := kap0_mem μ
  have ab1 : |μ| = μ := abs_of_pos hμ
  have ab2 : |(j : ℝ) * μ| = j * μ := abs_of_pos (by positivity)
  have b1 : |μ| ≤ μ₂ := by rw [ab1]; nlinarith
  have b2 : |(j : ℝ) * μ| ≤ μ₂ := by rw [ab2]; exact m2
  have hF0 : Fw κ μ = 0 := Fw_kap0 (hk0 μ (by rw [ab1]; exact m1))
  set y₁ := yn κ μ with hy₁
  set y₂ := yn κ (j * μ) with hy₂
  -- the real part of the Wronskian of the two solutions
  set w : SF ℝ ℂ := d1 y₂ * y₁ - y₂ * d1 y₁ with hw
  have hdw : d1 w = (qJ κ (j * μ) - qJ κ μ) * (y₂ * y₁) :=
    d1_wronskian (yn_ode κ _) (yn_ode κ μ)
  have hre : ∀ f : SF ℝ ℂ, d1 (SF.re f) = SF.re (d1 f) := fun f => D_re _ _
  have hI := integral_d1 (SF.re w) 0 3
  rw [hre, hdw] at hI
  have w3 : SF.re w 3 = 0 := by
    change (d1 y₂ 3 * y₁ 3 - y₂ 3 * d1 y₁ 3).re = 0
    rw [hy₁, hy₂, d1_yn_three, d1_yn_three]
    ring_nf; simp
  have w0 : SF.re w 0 = Fw κ (j * μ) / Complex.normSq (Jo κ (j * μ) 0) := by
    change (d1 y₂ 0 * y₁ 0 - y₂ 0 * d1 y₁ 0).re = _
    rw [hy₁, hy₂, yn_zero (h.Jo_ne k1 k2 b1), yn_zero (h.Jo_ne k1 k2 b2), mul_one, one_mul, Complex.sub_re,
      re_d1_yn_zero (h.Jo_ne k1 k2 b1), re_d1_yn_zero (h.Jo_ne k1 k2 b2), hF0, zero_div, sub_zero]
  rw [w3, w0, zero_sub] at hI
  -- the pointwise bound
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 3, -(SF.re ((qJ κ (j * μ) - qJ κ μ) * (y₂ * y₁)) θ) ≤
      vW θ * (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) -
        (j - 1) * ((Vp μ θ).im * ((y₁ θ).re * (y₁ θ).im)) -
        (j - 1) / j * ((Vp (j * μ) θ).im * ((y₂ θ).re * (y₂ θ).im)) := by
    intro θ hθ
    have e : -(SF.re ((qJ κ (j * μ) - qJ κ μ) * (y₂ * y₁)) θ) =
        ((Vp (j * μ) θ).re - (Vp μ θ).re) * ((y₂ θ).re * (y₁ θ).re - (y₂ θ).im * (y₁ θ).im) -
          ((Vp (j * μ) θ).im - (Vp μ θ).im) * ((y₂ θ).re * (y₁ θ).im + (y₂ θ).im * (y₁ θ).re) := by
      change -((qJ κ (j * μ) θ - qJ κ μ θ) * (y₂ θ * y₁ θ)).re = _
      rw [qJ_apply, qJ_apply]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
      ring
    rw [e]
    by_cases h2 : θ < 2
    · have hz : |θ| ≤ 2 := by rw [abs_of_nonneg hθ.1]; exact h2.le
      rw [Vp_zero (Or.inl hz), Vp_zero (Or.inl hz), vW_zero (Or.inl hz)]; simp
    · rw [not_lt] at h2
      have hθ4 : |θ| ≤ 4 := by rw [abs_of_nonneg hθ.1]; linarith [hθ.2]
      rw [(Vp_re_im μ θ).1, (Vp_re_im μ θ).2, (Vp_re_im (j * μ) θ).1, (Vp_re_im (j * μ) θ).2]
      have r1 := (Complex.abs_re_le_norm (y₁ θ)).trans (h.bound κ μ θ k1 k2 b1 hθ4).1
      have r2 := (Complex.abs_re_le_norm (y₂ θ)).trans (h.bound κ (j * μ) θ k1 k2 b2 hθ4).1
      have i1 := h.im κ μ θ k1 k2 b1 hθ4
      have i2 := h.im κ (j * μ) θ k1 k2 b2 hθ4
      rw [ab1] at i1
      rw [ab2] at i2
      have l1 := (Complex.abs_re_le_norm (y₂ θ - y₁ θ)).trans (h.lip κ (j * μ) μ θ k1 k2 b2 b1 hθ4)
      rw [Complex.sub_re] at l1
      have l2 : |(j : ℝ) * μ - μ| ≤ j * μ := by
        rw [abs_of_nonneg (by nlinarith)]; linarith
      exact algE (two_le_U0 h2) (U0_le hθ.1 hθ.2) (vW_nonneg hθ.1) hμ hjR m3 hc hA0.le r1 r2 i1 i2
        (l1.trans (by gcongr)) (h.re κ μ θ k1 k2 b1 h2 hθ.2) (h.re κ (j * μ) θ k1 k2 b2 h2 hθ.2) hsm
  -- integration
  have cV : ∀ ν (y : SF ℝ ℂ), Continuous fun θ => (Vp ν θ).im * ((y θ).re * (y θ).im) := fun ν y =>
    (Complex.continuous_im.comp (Vp ν).continuous).mul
      ((Complex.continuous_re.comp y.continuous).mul (Complex.continuous_im.comp y.continuous))
  have cv : Continuous fun θ => vW θ * (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) :=
    vW.continuous.mul continuous_const
  have c1 := continuous_const (y := (j : ℝ) - 1) |>.mul (cV μ y₁)
  have c2 := continuous_const (y := ((j : ℝ) - 1) / j) |>.mul (cV (j * μ) y₂)
  have hint : ∫ θ in (0 : ℝ)..3, -(SF.re ((qJ κ (j * μ) - qJ κ μ) * (y₂ * y₁)) θ) ≤
      ∫ θ in (0 : ℝ)..3, (vW θ * (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) -
        (j - 1) * ((Vp μ θ).im * ((y₁ θ).re * (y₁ θ).im)) -
        (j - 1) / j * ((Vp (j * μ) θ).im * ((y₂ θ).re * (y₂ θ).im))) :=
    intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 3)
      ((SF.re ((qJ κ (j * μ) - qJ κ μ) * (y₂ * y₁))).continuous.neg.intervalIntegrable _ _)
      (((cv.sub c1).sub c2).intervalIntegrable _ _) hpt
  have hsplit : ∫ θ in (0 : ℝ)..3, (vW θ * (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) -
        (j - 1) * ((Vp μ θ).im * ((y₁ θ).re * (y₁ θ).im)) -
        (j - 1) / j * ((Vp (j * μ) θ).im * ((y₂ θ).re * (y₂ θ).im))) =
      (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) -
        (j - 1) * (∫ θ in (0 : ℝ)..3, (Vp μ θ).im * ((y₁ θ).re * (y₁ θ).im)) -
        (j - 1) / j * ∫ θ in (0 : ℝ)..3, (Vp (j * μ) θ).im * ((y₂ θ).re * (y₂ θ).im) := by
    rw [integral_comb cv (cV μ y₁) (cV (j * μ) y₂), integral_const_vW]
  rw [intervalIntegral.integral_neg, hI, neg_neg, hsplit] at hint
  have p1 := h.im_int k1 k2 b1
  have p2 := h.im_int k1 k2 b2
  have q1 : 0 ≤ ((j : ℝ) - 1) * ∫ θ in (0 : ℝ)..3, (Vp μ θ).im * ((y₁ θ).re * (y₁ θ).im) :=
    mul_nonneg (by linarith) p1
  have q2 : 0 ≤ ((j : ℝ) - 1) / j * ∫ θ in (0 : ℝ)..3, (Vp (j * μ) θ).im * ((y₂ θ).re * (y₂ θ).im) :=
    mul_nonneg (div_nonneg (by linarith) hj0.le) p2
  have hfin : Fw κ (j * μ) / Complex.normSq (Jo κ (j * μ) 0) ≤ -(c ^ 2 / 100 * μ ^ 2) := by
    have h1 : A ^ 2 * j ^ 3 * μ ^ 3 ≤ c ^ 2 / 100 * μ ^ 2 := by
      calc A ^ 2 * j ^ 3 * μ ^ 3 = (A ^ 2 * j ^ 3 * μ) * μ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ c ^ 2 * μ ^ 2 := by positivity
    linarith
  have hns : c ^ 2 ≤ Complex.normSq (Jo κ (j * μ) 0) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hc.le (h.ne κ _ k1 k2 b2) 2
  have hns0 : 0 < Complex.normSq (Jo κ (j * μ) 0) := (by positivity : (0 : ℝ) < c ^ 2).trans_le hns
  rw [div_le_iff₀ hns0] at hfin
  refine hfin.trans ?_
  have h3 : 0 ≤ c ^ 2 / 100 * μ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hns h3]

end MHD
