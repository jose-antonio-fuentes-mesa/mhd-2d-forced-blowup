/-
The Jost solution of `y'' = (κ² - V^{(μ)}) y`, that is, the solution equal to `e^{-κ(θ-3)}` for `θ ≥ 3`,
and the marginal wavenumber `κ_c`. This takes the place of Lemma 7.1 of the paper.
-/
import Mhd.Shear.Potential

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The coefficient `κ² - V^{(μ)}`. -/
def qJ (κ μ : ℝ) : SF ℝ ℂ := const ((κ ^ 2 : ℝ) : ℂ) - Vp μ

theorem qJ_apply (κ μ θ : ℝ) : qJ κ μ θ = ((κ ^ 2 : ℝ) : ℂ) - Vp μ θ := rfl

/-- **The Jost solution**, normalised by `y(3) = 1`, `y'(3) = -κ`. -/
def Jo (κ μ : ℝ) : SF ℝ ℂ := (exists_ode2 (qJ κ μ) 3 1 ((-κ : ℝ) : ℂ)).choose

theorem Jo_ode (κ μ : ℝ) : d1 (d1 (Jo κ μ)) = qJ κ μ * Jo κ μ :=
  (exists_ode2 (qJ κ μ) 3 1 ((-κ : ℝ) : ℂ)).choose_spec.1
theorem Jo_three (κ μ : ℝ) : Jo κ μ 3 = 1 := (exists_ode2 (qJ κ μ) 3 1 ((-κ : ℝ) : ℂ)).choose_spec.2.1
theorem d1_Jo_three (κ μ : ℝ) : d1 (Jo κ μ) 3 = ((-κ : ℝ) : ℂ) :=
  (exists_ode2 (qJ κ μ) 3 1 ((-κ : ℝ) : ℂ)).choose_spec.2.2

theorem qJ_bound {B K κ μ : ℝ} (hB : ∀ θ, ‖Vp μ θ‖ ≤ B) (hκ : |κ| ≤ K) (θ : ℝ) :
    ‖qJ κ μ θ‖ ≤ K ^ 2 + B := by
  rw [qJ_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hB θ))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hκ 2

/-- Uniform bounds for the Jost solutions on `|θ| ≤ 4`, and Lipschitz dependence on `(κ, μ)`. -/
theorem exists_Jo_bounds (K : ℝ) (hK : 0 ≤ K) : ∃ A : ℝ, 1 ≤ A ∧
    (∀ κ μ θ : ℝ, |κ| ≤ K → |μ| ≤ 1 → |θ| ≤ 4 → ‖Jo κ μ θ‖ ≤ A ∧ ‖d1 (Jo κ μ) θ‖ ≤ A) ∧
    (∀ κ κ' μ μ' θ : ℝ, |κ| ≤ K → |κ'| ≤ K → |μ| ≤ 1 → |μ'| ≤ 1 → |θ| ≤ 4 →
      ‖Jo κ μ θ - Jo κ' μ' θ‖ ≤ A * (|κ - κ'| + |μ - μ'|) ∧
      ‖d1 (Jo κ μ) θ - d1 (Jo κ' μ') θ‖ ≤ A * (|κ - κ'| + |μ - μ'|)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_Vp 0
  obtain ⟨B', hB0', hB'⟩ := exists_bound_vW
  have h34 : |(3 : ℝ)| ≤ 4 := by norm_num
  set M := K ^ 2 + B with hM
  have hM0 : 0 ≤ M := by positivity
  set E := Real.exp ((1 + M) * (2 * 4)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set A₁ := (1 + K) * E with hA₁
  have hA₁1 : 1 ≤ A₁ := by nlinarith
  have hbd : ∀ κ μ θ : ℝ, |κ| ≤ K → |μ| ≤ 1 → |θ| ≤ 4 → ‖Jo κ μ θ‖ ≤ A₁ ∧ ‖d1 (Jo κ μ) θ‖ ≤ A₁ := by
    intro κ μ θ hκ hμ hθ
    have h := ode2_bound (u := Jo κ μ) (q := qJ κ μ) (s₀ := 3) (R := 4) (M := M) (δ := 1 + K) (ε := 0)
      h34 hM0 le_rfl (fun θ _ => qJ_bound (fun θ => hB μ θ hμ) hκ θ)
      (fun θ _ => by rw [Jo_ode]; simp) (by rw [Jo_three, norm_one]; linarith)
      (by rw [d1_Jo_three, Complex.norm_real, Real.norm_eq_abs, abs_neg]; linarith) hθ
    rwa [add_zero] at h
  set A := A₁ + (1 + (2 * K + B') * A₁) * E with hA
  have hA₂ : 0 ≤ (1 + (2 * K + B') * A₁) * E := by positivity
  refine ⟨A, by linarith, fun κ μ θ hκ hμ hθ => ?_, fun κ κ' μ μ' θ hκ hκ' hμ hμ' hθ => ?_⟩
  · obtain ⟨h1, h2⟩ := hbd κ μ θ hκ hμ hθ
    exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩
  · set d := |κ - κ'| + |μ - μ'| with hd
    have hd0 : 0 ≤ d := by positivity
    have hq : ∀ θ, ‖qJ κ μ θ - qJ κ' μ' θ‖ ≤ (2 * K + B') * d := by
      intro θ
      have e : qJ κ μ θ - qJ κ' μ' θ = (((κ - κ') * (κ + κ') : ℝ) : ℂ) - (Vp μ θ - Vp μ' θ) := by
        rw [qJ_apply, qJ_apply]; push_cast; ring
      have h1 : |κ + κ'| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
      rw [e]
      calc _ ≤ ‖(((κ - κ') * (κ + κ') : ℝ) : ℂ)‖ + ‖Vp μ θ - Vp μ' θ‖ := norm_sub_le _ _
        _ ≤ |κ - κ'| * (2 * K) + B' * |μ - μ'| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have := norm_Vp_sub_le hB' μ μ' θ
            gcongr
        _ ≤ _ := by
            rw [hd]
            have a1 := mul_nonneg hB0' (abs_nonneg (κ - κ'))
            have a2 := mul_nonneg hK (abs_nonneg (μ - μ'))
            nlinarith
    have h := ode2_bound (u := Jo κ μ - Jo κ' μ') (q := qJ κ μ) (s₀ := 3) (R := 4) (M := M) (δ := d)
      (ε := (2 * K + B') * d * A₁) h34 hM0 (by positivity)
      (fun θ _ => qJ_bound (fun θ => hB μ θ hμ) hκ θ)
      (fun θ hθ => by
        have e : d1 (d1 (Jo κ μ - Jo κ' μ')) θ - qJ κ μ θ * (Jo κ μ - Jo κ' μ') θ =
            (qJ κ μ θ - qJ κ' μ' θ) * Jo κ' μ' θ := by
          rw [map_sub, map_sub, Jo_ode, Jo_ode]
          change qJ κ μ θ * Jo κ μ θ - qJ κ' μ' θ * Jo κ' μ' θ - qJ κ μ θ * (Jo κ μ θ - Jo κ' μ' θ) = _
          ring
        rw [e, norm_mul]
        gcongr
        · exact hq θ
        · exact (hbd κ' μ' θ hκ' hμ' hθ).1)
      (by change ‖Jo κ μ 3 - Jo κ' μ' 3‖ ≤ d; rw [Jo_three, Jo_three, sub_self, norm_zero]; exact hd0)
      (by
        rw [map_sub]
        change ‖d1 (Jo κ μ) 3 - d1 (Jo κ' μ') 3‖ ≤ d
        rw [d1_Jo_three, d1_Jo_three, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : -κ - -κ' = -(κ - κ') := by ring
        rw [this, abs_neg, hd]
        linarith [abs_nonneg (μ - μ')]) hθ
    have hfin : (d + (2 * K + B') * d * A₁) * E ≤ A * d := by
      have : (d + (2 * K + B') * d * A₁) * E = (1 + (2 * K + B') * A₁) * E * d := by ring
      rw [this, hA]
      gcongr; linarith
    rw [map_sub] at h
    exact ⟨h.1.trans hfin, h.2.trans hfin⟩

/-! ### The real case `μ = 0` -/

theorem Vp_zero_conj : SF.conj (Vp 0) = Vp 0 := by
  have := Vp_neg_mu 0
  rw [neg_zero] at this
  exact this.symm

/-- The conjugate of a Jost solution. -/
theorem conj_Jo (κ μ : ℝ) : SF.conj (Jo κ μ) = Jo κ (-μ) := by
  have hc : ∀ f : SF ℝ ℂ, d1 (SF.conj f) = SF.conj (d1 f) := fun f => D_conj _ _
  refine ode2_unique (q := qJ κ (-μ)) (s₀ := 3) ?_ (Jo_ode _ _) ?_ ?_
  · rw [hc, hc, Jo_ode, map_mul, qJ, qJ, map_sub, conj_const, Complex.conj_ofReal, Vp_neg_mu]
  · rw [conj_apply, Jo_three, Jo_three, map_one]
  · rw [hc, conj_apply, d1_Jo_three, d1_Jo_three, Complex.conj_ofReal]

/-- The real Jost solution for `μ = 0`. -/
def Jr (κ : ℝ) : SF ℝ ℝ := re (Jo κ 0)

theorem ofReal_Jr (κ : ℝ) : (SF.ofReal (Jr κ) : SF ℝ ℂ) = Jo κ 0 := by
  refine ofReal_re_of_conj ?_
  rw [conj_Jo, neg_zero]

theorem Jr_eq (κ θ : ℝ) : ((Jr κ θ : ℝ) : ℂ) = Jo κ 0 θ := congrArg (fun F : SF ℝ ℂ => F θ) (ofReal_Jr κ)

theorem d1_ofReal (f : SF ℝ ℝ) : d1 (SF.ofReal f : SF ℝ ℂ) = SF.ofReal (d1 f) := D_ofReal _ _

theorem d1_Jr_eq (κ θ : ℝ) : ((d1 (Jr κ) θ : ℝ) : ℂ) = d1 (Jo κ 0) θ := by
  rw [← ofReal_Jr, d1_ofReal]; rfl

theorem Jr_three (κ : ℝ) : Jr κ 3 = 1 := by
  have := Jr_eq κ 3; rw [Jo_three] at this; exact_mod_cast this

theorem d1_Jr_three (κ : ℝ) : d1 (Jr κ) 3 = -κ := by
  have := d1_Jr_eq κ 3; rw [d1_Jo_three] at this; exact_mod_cast this

/-- `V₀ = v/U₀`. -/
def V0r : SF ℝ ℝ := re (Vp 0)

theorem V0r_apply (θ : ℝ) : V0r θ = vW θ / U0 θ := by
  change (Vp 0 θ).re = _
  rw [(Vp_re_im 0 θ).1]
  rcases eq_or_ne (U0 θ) 0 with h | h
  · rw [h]; simp
  · field_simp; ring

theorem V0r_nonneg {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ V0r θ := by
  rw [V0r_apply]; exact div_nonneg (vW_nonneg h) (U0_nonneg h)

theorem V0r_mul_U0 (θ : ℝ) : V0r θ * U0 θ = vW θ := by
  rw [V0r_apply]
  rcases eq_or_ne (U0 θ) 0 with h | h
  · have : vW θ = 0 := by
      refine vW_zero (Or.inl ?_)
      by_contra h'
      rw [not_le] at h'
      have := U0_ge_abs' h'.le
      rw [h, abs_zero] at this; linarith
    rw [this, h]; simp
  · field_simp

theorem Jr_ode (κ θ : ℝ) : d1 (d1 (Jr κ)) θ = (κ ^ 2 - V0r θ) * Jr κ θ := by
  have h1 : ((d1 (d1 (Jr κ)) θ : ℝ) : ℂ) = d1 (d1 (Jo κ 0)) θ := by
    rw [← ofReal_Jr, d1_ofReal, d1_ofReal]; rfl
  have h2 : ((V0r θ : ℝ) : ℂ) = Vp 0 θ := by
    have := ofReal_re_of_conj Vp_zero_conj
    exact congrArg (fun F : SF ℝ ℂ => F θ) this
  have h3 : ((d1 (d1 (Jr κ)) θ : ℝ) : ℂ) = (((κ ^ 2 - V0r θ) * Jr κ θ : ℝ) : ℂ) := by
    rw [h1, Jo_ode]
    change qJ κ 0 θ * Jo κ 0 θ = _
    rw [qJ_apply, ← h2, ← Jr_eq]; push_cast; ring
  exact_mod_cast h3

theorem integral_d1 (f : SF ℝ ℝ) (a b : ℝ) : ∫ θ in a..b, d1 f θ = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => f.hasDerivAt θ)
    ((d1 f).continuous.intervalIntegrable _ _)

theorem d1_mul (f g : SF ℝ ℝ) : d1 (f * g) = f * d1 g + g * d1 f := D_mul _ _ _

/-- The function `w = y'U₀ - yU₀'`, whose derivative is `κ² y U₀`. -/
theorem w_identity (κ θ : ℝ) : d1 (Jr κ) θ * U0 θ - Jr κ θ * W0 θ =
    -κ * U0 3 - ∫ s in θ..3, κ ^ 2 * (Jr κ s * U0 s) := by
  set w : SF ℝ ℝ := d1 (Jr κ) * U0 - Jr κ * W0 with hw
  have hd : ∀ s, d1 w s = κ ^ 2 * (Jr κ s * U0 s) := by
    intro s
    have : d1 w = (d1 (Jr κ) * W0 + U0 * d1 (d1 (Jr κ))) - (Jr κ * d1 W0 + W0 * d1 (Jr κ)) := by
      rw [hw, map_sub, d1_mul, d1_mul, d1_U0]
    rw [this]
    change (d1 (Jr κ) s * W0 s + U0 s * d1 (d1 (Jr κ)) s) - (Jr κ s * d1 W0 s + W0 s * d1 (Jr κ) s) = _
    have h1 := V0r_mul_U0 s
    rw [vW_apply] at h1
    rw [Jr_ode]
    linear_combination -(Jr κ s) * h1
  have h := integral_d1 w θ 3
  simp only [hd] at h
  have h3 : w 3 = -κ * U0 3 := by
    change d1 (Jr κ) 3 * U0 3 - Jr κ 3 * W0 3 = _
    rw [d1_Jr_three, W0_zero (by norm_num)]; ring
  rw [h, h3]
  change d1 (Jr κ) θ * U0 θ - Jr κ θ * W0 θ = _ - (_ - (d1 (Jr κ) θ * U0 θ - Jr κ θ * W0 θ))
  ring

/-- **The Jost solution is positive on `[0, 3]`.** -/
theorem Jr_pos {κ θ : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ θ) (h3 : θ ≤ 3) : 0 < Jr κ θ := by
  by_contra hneg
  rw [not_lt] at hneg
  set S := {s ∈ Icc (0 : ℝ) 3 | Jr κ s ≤ 0} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le (Jr κ).continuous continuous_const)
  obtain ⟨s, ⟨hs, hs0⟩, hmax⟩ := hSc.exists_isGreatest ⟨θ, ⟨h0, h3⟩, hneg⟩
  have hs3 : s < 3 := lt_of_le_of_ne hs.2 fun h => by rw [h, Jr_three] at hs0; linarith
  have hpos : ∀ u ∈ Ioc s 3, 0 < Jr κ u := by
    intro u hu
    by_contra h
    exact absurd (hmax ⟨⟨hs.1.trans hu.1.le, hu.2⟩, not_lt.1 h⟩) (not_le.2 hu.1)
  have hz : Jr κ s = 0 := by
    refine le_antisymm hs0 ?_
    have hlim : Tendsto (⇑(Jr κ)) (𝓝[>] s) (𝓝 (Jr κ s)) := (Jr κ).continuous.continuousWithinAt
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hs3] with u hu using (hpos u hu).le
  have hd : 0 ≤ d1 (Jr κ) s := by
    have h1 := ((Jr κ).hasDerivAt s).tendsto_slope_zero_right
    refine ge_of_tendsto h1 ?_
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 3 - s :=
      (Filter.Tendsto.mono_left tendsto_id nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    rw [hz, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht0'.le) (hpos _ ⟨by linarith, by linarith⟩).le
  have hw := w_identity κ s
  have hint : 0 ≤ ∫ u in s..3, κ ^ 2 * (Jr κ u * U0 u) := by
    refine intervalIntegral.integral_nonneg hs3.le fun u hu => ?_
    have h1 : 0 ≤ Jr κ u := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, hz]
      · exact (hpos u ⟨h, hu.2⟩).le
    have h2 := U0_nonneg (hs.1.trans hu.1)
    positivity
  have hU3 : 2 ≤ U0 3 := two_le_U0 (by norm_num)
  have hUs := U0_nonneg hs.1
  rw [hz, zero_mul, sub_zero] at hw
  have : 0 ≤ d1 (Jr κ) s * U0 s := mul_nonneg hd hUs
  nlinarith

/-- `y(0) ≥ κ U₀(3) ≥ 2κ`. -/
theorem Jr_zero_ge {κ : ℝ} (hκ : 0 < κ) : 2 * κ ≤ Jr κ 0 := by
  have hw := w_identity κ 0
  rw [U0_zero, mul_zero, zero_sub, W0_one (by norm_num), mul_one] at hw
  have hint : 0 ≤ ∫ u in (0 : ℝ)..3, κ ^ 2 * (Jr κ u * U0 u) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    have h1 := (Jr_pos hκ hu.1 hu.2).le
    have h2 := U0_nonneg hu.1
    positivity
  have hU3 : 2 ≤ U0 3 := two_le_U0 (by norm_num)
  nlinarith

/-- `y(θ) ≥ U₀(θ)/U₀(3)`; in particular `y ≥ 2/3` on `[2, 3]`. -/
theorem Jr_ge {κ θ : ℝ} (hκ : 0 < κ) (h2 : 2 ≤ θ) (h3 : θ ≤ 3) : 2 / 3 ≤ Jr κ θ := by
  -- the quotient `y/U₀` is decreasing
  have hanti : AntitoneOn (fun s => Jr κ s / U0 s) (Icc 2 3) := by
    have hUne : ∀ s ∈ Icc (2 : ℝ) 3, U0 s ≠ 0 := fun s hs => by linarith [two_le_U0 hs.1]
    have hder : ∀ s ∈ Icc (2 : ℝ) 3, HasDerivAt (fun s => Jr κ s / U0 s)
        ((d1 (Jr κ) s * U0 s - Jr κ s * W0 s) / U0 s ^ 2) s := fun s hs =>
      ((Jr κ).hasDerivAt s).div (hasDerivAt_U0 s) (hUne s hs)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hder s hs').deriv, w_identity]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hint : 0 ≤ ∫ u in s..3, κ ^ 2 * (Jr κ u * U0 u) := by
      refine intervalIntegral.integral_nonneg hs'.2 fun u hu => ?_
      have h1 := (Jr_pos hκ (by linarith [hs'.1, hu.1]) hu.2).le
      have h2 := U0_nonneg (θ := u) (by linarith [hs'.1, hu.1])
      positivity
    have hU3 : 2 ≤ U0 3 := two_le_U0 (by norm_num)
    nlinarith
  have h := hanti ⟨h2, h3⟩ ⟨by norm_num, le_rfl⟩ h3
  simp only [Jr_three] at h
  have hU3 : 2 ≤ U0 3 := two_le_U0 (by norm_num)
  have hU3' : U0 3 ≤ 3 := U0_le (by norm_num) le_rfl
  have hU := two_le_U0 h2
  rw [div_le_div_iff₀ (by linarith) (by linarith), one_mul] at h
  have hJ := (Jr_pos hκ (by linarith) h3).le
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- The logarithmic derivative at the origin is strictly decreasing in `κ`. -/
theorem Jr_ratio_strictAnti {κ κ' : ℝ} (hκ : 0 < κ) (h : κ < κ') :
    d1 (Jr κ') 0 * Jr κ 0 < d1 (Jr κ) 0 * Jr κ' 0 := by
  set w : SF ℝ ℝ := d1 (Jr κ') * Jr κ - Jr κ' * d1 (Jr κ) with hw
  have hd : ∀ s, d1 w s = (κ' ^ 2 - κ ^ 2) * (Jr κ' s * Jr κ s) := by
    intro s
    have : d1 w = (d1 (Jr κ') * d1 (Jr κ) + Jr κ * d1 (d1 (Jr κ'))) -
        (Jr κ' * d1 (d1 (Jr κ)) + d1 (Jr κ) * d1 (Jr κ')) := by
      rw [hw, map_sub, d1_mul, d1_mul]
    rw [this]
    change (d1 (Jr κ') s * d1 (Jr κ) s + Jr κ s * d1 (d1 (Jr κ')) s) -
      (Jr κ' s * d1 (d1 (Jr κ)) s + d1 (Jr κ) s * d1 (Jr κ') s) = _
    rw [Jr_ode, Jr_ode]; ring
  have h1 := integral_d1 w 0 3
  simp only [hd] at h1
  have h3 : w 3 = κ - κ' := by
    change d1 (Jr κ') 3 * Jr κ 3 - Jr κ' 3 * d1 (Jr κ) 3 = _
    rw [d1_Jr_three, d1_Jr_three, Jr_three, Jr_three]; ring
  have h0 : w 0 = d1 (Jr κ') 0 * Jr κ 0 - Jr κ' 0 * d1 (Jr κ) 0 := rfl
  have hint : 0 ≤ ∫ s in (0 : ℝ)..3, (κ' ^ 2 - κ ^ 2) * (Jr κ' s * Jr κ s) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    have a1 := (Jr_pos hκ hu.1 hu.2).le
    have a2 := (Jr_pos (hκ.trans h) hu.1 hu.2).le
    have a3 : 0 ≤ κ' ^ 2 - κ ^ 2 := by nlinarith
    positivity
  rw [h1, h3, h0] at hint
  linarith

/-- **The marginal wavenumber** `κ_c` (it takes the place of Lemma 7.1): the Jost solution for `μ = 0` is even. -/
theorem exists_kappac : ∃ κc : ℝ, 0 < κc ∧ d1 (Jr κc) 0 = 0 := by
  -- large `κ`
  obtain ⟨B, hB0, hB⟩ := exists_bound_vW
  set K := B + 1 with hK
  have hK1 : 1 ≤ K := by linarith
  have hbig : d1 (Jr K) 0 < 0 := by
    have h1 := integral_d1 (d1 (Jr K)) 0 3
    rw [d1_Jr_three] at h1
    have hint : 0 ≤ ∫ s in (0 : ℝ)..3, d1 (d1 (Jr K)) s := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
      rw [Jr_ode]
      refine mul_nonneg ?_ (Jr_pos (by linarith) hu.1 hu.2).le
      have hV : V0r u ≤ B := by
        by_cases h : |u| ≤ 2
        · rw [V0r_apply, vW_zero (Or.inl h), zero_div]; exact hB0
        · rw [not_le, abs_of_nonneg hu.1] at h
          have := two_le_U0 h.le
          rw [V0r_apply, div_le_iff₀ (by linarith)]
          have h2 := (le_abs_self _).trans (hB u)
          nlinarith
      nlinarith
    linarith
  -- small `κ`
  obtain ⟨A, hA1, -, hA⟩ := exists_Jo_bounds K (by linarith)
  have hcont : ∀ κ κ' : ℝ, |κ| ≤ K → |κ'| ≤ K →
      |d1 (Jr κ) 0 - d1 (Jr κ') 0| ≤ A * |κ - κ'| := by
    intro κ κ' h1 h2
    have := (hA κ κ' 0 0 0 h1 h2 (by norm_num) (by norm_num) (by norm_num)).2
    rw [← d1_Jr_eq, ← d1_Jr_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    simpa using this
  have hzero : d1 (Jr 0) 0 * U0 3 = 1 := by
    -- for `κ = 0` the solution is `U₀/U₀(3)`
    have hU3 : 2 ≤ U0 3 := two_le_U0 (by norm_num)
    have h1 : (Jo 0 0) = SF.ofReal (const (U0 3)⁻¹ * U0) := by
      refine ode2_unique (Jo_ode 0 0) (q := qJ 0 0) (s₀ := 3) ?_ ?_ ?_
      · rw [d1_ofReal, d1_ofReal]
        ext θ
        have hd : d1 (d1 (const (U0 3)⁻¹ * U0)) = const (U0 3)⁻¹ * d1 W0 := by
          have hc : ∀ f : SF ℝ ℝ, d1 (const (U0 3)⁻¹ * f) = const (U0 3)⁻¹ * d1 f := fun f => by
            rw [d1_mul, d1, D_const, mul_zero, add_zero]
          rw [hc, hc, d1_U0]
        rw [hd]
        change (((U0 3)⁻¹ * d1 W0 θ : ℝ) : ℂ) = qJ 0 0 θ * (((U0 3)⁻¹ * U0 θ : ℝ) : ℂ)
        have h2 : ((V0r θ : ℝ) : ℂ) = Vp 0 θ :=
          congrArg (fun F : SF ℝ ℂ => F θ) (ofReal_re_of_conj Vp_zero_conj)
        have h3 := V0r_mul_U0 θ
        rw [vW_apply] at h3
        rw [qJ_apply, ← h2]
        have h4 : d1 W0 θ = -(V0r θ * U0 θ) := by rw [h3, neg_neg]
        rw [h4]; push_cast; ring
      · rw [Jo_three]
        change (1 : ℂ) = (((U0 3)⁻¹ * U0 3 : ℝ) : ℂ)
        rw [inv_mul_cancel₀ (by linarith)]; norm_num
      · rw [d1_Jo_three, d1_ofReal, d1_mul, d1_U0]
        change ((-0 : ℝ) : ℂ) = (((U0 3)⁻¹ * W0 3 + U0 3 * d1 (const (U0 3)⁻¹ : SF ℝ ℝ) 3 : ℝ) : ℂ)
        rw [W0_zero (by norm_num), d1, D_const]; simp
    have h2 := d1_Jr_eq 0 0
    rw [h1, d1_ofReal, d1_mul, d1_U0] at h2
    change ((d1 (Jr 0) 0 : ℝ) : ℂ) = (((U0 3)⁻¹ * W0 0 + U0 0 * d1 (const (U0 3)⁻¹ : SF ℝ ℝ) 0 : ℝ) : ℂ) at h2
    rw [W0_one (by norm_num), U0_zero] at h2
    have h3 : d1 (Jr 0) 0 = (U0 3)⁻¹ * 1 + 0 * d1 (const (U0 3)⁻¹ : SF ℝ ℝ) 0 := by exact_mod_cast h2
    rw [h3, mul_one, zero_mul, add_zero, inv_mul_cancel₀ (by linarith)]
  have hU3 : 2 ≤ U0 3 := two_le_U0 (by norm_num)
  have hU3' : U0 3 ≤ 3 := U0_le (by norm_num) le_rfl
  have hz : 1 / 3 ≤ d1 (Jr 0) 0 := by
    rw [div_le_iff₀ (by norm_num)]
    have : 0 < d1 (Jr 0) 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    nlinarith
  set κ₁ := 1 / (6 * A) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκ₁1 : κ₁ ≤ 1 := by
    rw [hκ₁, div_le_one (by positivity)]; linarith
  have hsmall : 0 < d1 (Jr κ₁) 0 := by
    have h1 := hcont κ₁ 0 (by rw [abs_of_pos hκ₁0]; linarith) (by simpa using by linarith)
    rw [sub_zero, abs_of_pos hκ₁0] at h1
    have h2 : A * κ₁ = 1 / 6 := by rw [hκ₁]; field_simp
    rw [h2, abs_le] at h1
    linarith [h1.1]
  -- the intermediate value theorem
  have hc : ContinuousOn (fun κ => d1 (Jr κ) 0) (Icc κ₁ K) := by
    refine LipschitzOnWith.continuousOn (K := A.toNNReal) (LipschitzOnWith.of_dist_le_mul ?_)
    intro κ hκ κ' hκ'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    exact hcont κ κ' (abs_le.2 ⟨by linarith [hκ.1], hκ.2⟩) (abs_le.2 ⟨by linarith [hκ'.1], hκ'.2⟩)
  obtain ⟨κ, hκ, hκ0⟩ := intermediate_value_Icc' (by linarith) hc ⟨hbig.le, hsmall.le⟩
  exact ⟨κ, hκ₁0.trans_le hκ.1, hκ0⟩

/-- The marginal wavenumber. -/
def kappac : ℝ := exists_kappac.choose
theorem kappac_pos : 0 < kappac := exists_kappac.choose_spec.1
theorem d1_Jr_kappac : d1 (Jr kappac) 0 = 0 := exists_kappac.choose_spec.2

/-- The sign of `y'(0)`: positive for `κ < κ_c`, negative for `κ > κ_c`. -/
theorem d1_Jr_pos {κ : ℝ} (h0 : 0 < κ) (h : κ < kappac) : 0 < d1 (Jr κ) 0 := by
  have h1 := Jr_ratio_strictAnti h0 h
  rw [d1_Jr_kappac, zero_mul] at h1
  exact pos_of_mul_pos_left h1 (Jr_pos kappac_pos le_rfl (by norm_num)).le

theorem d1_Jr_neg {κ : ℝ} (h : kappac < κ) : d1 (Jr κ) 0 < 0 := by
  have h1 := Jr_ratio_strictAnti kappac_pos h
  rw [d1_Jr_kappac, zero_mul] at h1
  by_contra h2
  exact absurd h1 (not_lt.2 (mul_nonneg (not_lt.1 h2) (Jr_pos kappac_pos le_rfl (by norm_num)).le))

end MHD
