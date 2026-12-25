/-
Bounds for all the derivatives of the solutions of Section 7 of the paper, uniform in the parameters, and
the exact form of the Jost solution for `θ ≥ 3`.
-/
import Mhd.Shear.Secular

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The derivatives of a solution of `u'' = q u` in terms of `u`, `u'` and the derivatives of `q`. -/
theorem ode2_deriv_bound (Q : ℕ → ℝ) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (u q : SF ℝ ℂ) (θ A : ℝ), 0 ≤ A →
    d1 (d1 u) = q * u → (∀ m, ‖itd m q θ‖ ≤ Q m) → ‖u θ‖ ≤ A → ‖d1 u θ‖ ≤ A →
    ∀ m ≤ n, ‖itd m u θ‖ ≤ c * A := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun u q θ A _ _ _ h0 _ m hm => ?_⟩
    rw [Nat.le_zero.1 hm, one_mul]; exact h0
  | succ n ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    set M := ∑ i ∈ Finset.range (n + 1), |Q i| with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1 + c + 2 ^ n * M * c, by positivity, fun u q θ A hA hode hq h0 h1 m hm => ?_⟩
    have hcA : 0 ≤ c * A := by positivity
    have hMA : 0 ≤ 2 ^ n * M * c * A := by positivity
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · refine (hc u q θ A hA hode hq h0 h1 m (by omega)).trans ?_
      nlinarith
    · have hmn : m = n + 1 := le_antisymm hm h
      subst hmn
      rcases n with _ | n
      · rw [itd_succ']
        change ‖d1 u θ‖ ≤ _
        nlinarith
      · rw [itd_succ', itd_succ', hode]
        have h2 := norm_itd_mul_le (f := q) (g := u) (t := θ) (n := n) (A := M) (B := c * A) (c := 1) hM0
          zero_le_one (fun a ha => by
            rw [one_pow, mul_one]
            refine (hq a).trans ((le_abs_self _).trans ?_)
            exact Finset.single_le_sum (f := fun i => |Q i|) (fun _ _ => abs_nonneg _)
              (Finset.mem_range.2 (by omega)))
          (fun b hb => by
            rw [one_pow, mul_one]; exact hc u q θ A hA hode hq h0 h1 b (by omega))
        rw [one_pow, mul_one] at h2
        refine h2.trans ?_
        have h3 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : 2 ^ n * M * (c * A) ≤ 2 ^ (n + 1) * M * (c * A) := by gcongr
        nlinarith

/-- The derivatives of the coefficient. -/
theorem exists_bound_qJ (K : ℝ) : ∃ Q : ℕ → ℝ, ∀ κ μ θ : ℝ, |κ| ≤ K → |μ| ≤ 1 →
    ∀ n, ‖itd n (qJ κ μ) θ‖ ≤ Q n := by
  choose B hB0 hB using exists_bound_Vp
  refine ⟨fun n => K ^ 2 + B n, fun κ μ θ hκ hμ n => ?_⟩
  have h2 : ‖itd n (Vp μ) θ‖ ≤ B n := hB n μ θ hμ
  have hκ2 : ‖((κ ^ 2 : ℝ) : ℂ)‖ ≤ K ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hκ 2
  have e : itd n (qJ κ μ) = itd n (const ((κ ^ 2 : ℝ) : ℂ)) - itd n (Vp μ) := by
    have h1 := itd_add n (const ((κ ^ 2 : ℝ) : ℂ)) (const (-1) * Vp μ)
    rw [itd_const_mul] at h1
    have e2 : ∀ f : SF ℝ ℂ, const ((κ ^ 2 : ℝ) : ℂ) + const (-1) * f = const ((κ ^ 2 : ℝ) : ℂ) - f :=
      fun f => by rw [map_neg, map_one]; ring
    rw [e2] at h1
    rw [qJ, h1, map_neg, map_one]; ring
  rw [e]
  change ‖itd n (const ((κ ^ 2 : ℝ) : ℂ)) θ - itd n (Vp μ) θ‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
  cases n with
  | zero => exact hκ2
  | succ n => rw [itd_const_succ]; simp; positivity

/-- **Uniform bounds for all the derivatives of the Jost solutions.** -/
theorem exists_bound_Jo (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ κ μ θ : ℝ, |κ| ≤ K → |μ| ≤ 1 →
    |θ| ≤ 4 → ‖itd n (Jo κ μ) θ‖ ≤ B := by
  obtain ⟨Q, hQ⟩ := exists_bound_qJ K
  obtain ⟨A, hA1, hA, -⟩ := exists_Jo_bounds K hK
  obtain ⟨c, hc0, hc⟩ := ode2_deriv_bound Q n
  refine ⟨c * A, by positivity, fun κ μ θ hκ hμ hθ => ?_⟩
  obtain ⟨h1, h2⟩ := hA κ μ θ hκ hμ hθ
  exact hc _ _ θ A (by linarith) (Jo_ode κ μ) (hQ κ μ θ hκ hμ) h1 h2 n le_rfl

/-- The derivatives of `1/(U₀ - iμ)`. -/
theorem exists_bound_Di (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ θ : ℝ, |μ| ≤ 1 → |θ| ≤ 4 → ‖itd n (Di μ) θ‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-4 : ℝ)) (b := 4))).exists_bound_of_continuousOn
    ((fun F : SF (ℝ × ℝ) ℂ => D (0, 1) F)^[n] DG).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun μ θ hμ hθ => ?_⟩
  have key : ∀ F : SF (ℝ × ℝ) ℂ, d1 (comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id) F) =
      comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id) (D (0, 1) F) := by
    intro F
    ext θ
    rw [d1, D_comp_apply, comp_apply, D_apply]
    congr 1
    have : HasFDerivAt (fun θ : ℝ => (μ, θ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) θ := hasFDerivAt_prodMk_right μ θ
    rw [this.fderiv]; rfl
  have h : itd n (Di μ) = comp (fun θ => (μ, θ)) (contDiff_const.prodMk contDiff_id)
      ((fun F : SF (ℝ × ℝ) ℂ => D (0, 1) F)^[n] DG) := by
    clear hB
    induction n with
    | zero => rfl
    | succ n ih => rw [itd_succ, ih, key, Function.iterate_succ_apply']
  rw [h]
  exact (hB (μ, θ) ⟨abs_le.1 hμ, abs_le.1 hθ⟩).trans (le_max_left _ _)

/-! ### The second solution at the resonance -/

/-- The solution with `χ(0) = 0`, `χ'(0) = 1`. -/
def chs (μ : ℝ) : SF ℝ ℂ := (exists_ode2 (qJ (kap0 μ) μ) 0 0 1).choose
theorem chs_ode (μ : ℝ) : d1 (d1 (chs μ)) = qJ (kap0 μ) μ * chs μ :=
  (exists_ode2 (qJ (kap0 μ) μ) 0 0 1).choose_spec.1
theorem chs_zero (μ : ℝ) : chs μ 0 = 0 := (exists_ode2 (qJ (kap0 μ) μ) 0 0 1).choose_spec.2.1
theorem d1_chs_zero (μ : ℝ) : d1 (chs μ) 0 = 1 := (exists_ode2 (qJ (kap0 μ) μ) 0 0 1).choose_spec.2.2

/-- The Wronskian of two solutions of the same equation is constant. -/
theorem wronskian_const {u v q : SF ℝ ℂ} (hu : d1 (d1 u) = q * u) (hv : d1 (d1 v) = q * v) (θ θ' : ℝ) :
    d1 u θ * v θ - u θ * d1 v θ = d1 u θ' * v θ' - u θ' * d1 v θ' := by
  have h := d1_wronskian hu hv
  rw [sub_self, zero_mul] at h
  set w := d1 u * v - u * d1 v
  have hd : ∀ t, HasDerivAt (⇑w) 0 t := fun t => by have := w.hasDerivAt t; rwa [h] at this
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) θ θ'

/-- `χ'γ - χγ' = 1`. -/
theorem chs_wronskian {μ : ℝ} (hJ : Jo (kap0 μ) μ 0 ≠ 0) (θ : ℝ) :
    d1 (chs μ) θ * gam μ θ - chs μ θ * d1 (gam μ) θ = 1 := by
  have h := wronskian_const (chs_ode μ) (yn_ode (kap0 μ) μ) θ 0
  rw [chs_zero, d1_chs_zero, yn_zero hJ] at h
  rw [gam, h]; ring

theorem exists_bound_chs (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ θ : ℝ, |μ| ≤ 1 → |θ| ≤ 4 →
    ‖itd n (chs μ) θ‖ ≤ B := by
  obtain ⟨Q, hQ⟩ := exists_bound_qJ kmax
  obtain ⟨B, hB0, hB⟩ := exists_bound_Vp 0
  obtain ⟨c, hc0, hc⟩ := ode2_deriv_bound Q n
  set M := kmax ^ 2 + B with hM
  have hM0 : 0 ≤ M := by positivity
  set A := (1 + 0) * Real.exp ((1 + M) * (2 * 4)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨c * A, by positivity, fun μ θ hμ hθ => ?_⟩
  have hκ : |kap0 μ| ≤ kmax := by rw [abs_of_pos (kap0_pos μ)]; exact (kap0_mem μ).2
  obtain ⟨h1, h2⟩ := ode2_bound (u := chs μ) (q := qJ (kap0 μ) μ) (s₀ := 0) (R := 4) (M := M) (δ := 1)
    (ε := 0) (by norm_num) hM0 le_rfl (fun θ _ => qJ_bound (fun θ => hB μ θ hμ) hκ θ)
    (fun θ _ => by rw [chs_ode]; simp) (by rw [chs_zero]; simp) (by rw [d1_chs_zero]; simp) hθ
  exact hc _ _ θ A hA0 (chs_ode μ) (hQ _ μ θ hκ hμ) h1 h2 n le_rfl

/-! ### The Jost solution for `θ ≥ 3` -/

/-- One-sided uniqueness. -/
theorem ode2_right {u : SF ℝ ℂ} {s₀ M : ℝ} (hM : 0 ≤ M) (h : ∀ t, s₀ ≤ t → ‖d1 (d1 u) t‖ ≤ M * ‖u t‖)
    (h0 : u s₀ = 0) (h1 : d1 u s₀ = 0) {θ : ℝ} (hθ : s₀ ≤ θ) : u θ = 0 := by
  set f : ℝ → ℂ × ℂ := fun t => (u t, d1 u t) with hf
  have hfd : ∀ t, HasDerivAt f (d1 u t, d1 (d1 u) t) t := fun t =>
    (u.hasDerivAt t).prodMk ((d1 u).hasDerivAt t)
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := f)
    (f' := fun t => (d1 u t, d1 (d1 u) t)) (δ := 0) (K := 1 + M) (ε := 0) (a := s₀) (b := θ)
    (fun t _ => (hfd t).continuousAt.continuousWithinAt) (fun t _ => (hfd t).hasDerivWithinAt)
    (by simp [hf, h0, h1]) (fun t ht => by
      have n1 : ‖u t‖ ≤ ‖f t‖ := norm_fst_le (f t)
      have n2 : ‖d1 u t‖ ≤ ‖f t‖ := norm_snd_le (f t)
      have n0 := norm_nonneg (f t)
      rw [Prod.norm_def, add_zero]
      refine max_le ?_ ?_
      · change ‖d1 u t‖ ≤ _
        nlinarith
      · refine (h t ht.1).trans ?_
        nlinarith [mul_le_mul_of_nonneg_left n1 hM]) θ ⟨hθ, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith)] at g
  have g' : ‖f θ‖ ≤ 0 := by simpa using g
  have := (norm_fst_le (f θ)).trans g'
  exact norm_le_zero_iff.1 this

/-- The exponential `e^{-κ(θ-3)}`. -/
def expE (κ : ℝ) : SF ℝ ℂ := SF.ofReal ⟨fun θ => Real.exp (-κ * (θ - 3)), by fun_prop⟩

theorem expE_apply (κ θ : ℝ) : expE κ θ = ((Real.exp (-κ * (θ - 3)) : ℝ) : ℂ) := rfl

theorem d1_expE (κ : ℝ) : d1 (expE κ) = const ((-κ : ℝ) : ℂ) * expE κ := by
  have h : d1 (⟨fun θ => Real.exp (-κ * (θ - 3)), by fun_prop⟩ : SF ℝ ℝ) =
      const (-κ) * ⟨fun θ => Real.exp (-κ * (θ - 3)), by fun_prop⟩ := by
    ext θ
    rw [d1_apply]
    have h1 : HasDerivAt (fun θ : ℝ => -κ * (θ - 3)) (-κ) θ := by
      simpa using ((hasDerivAt_id' θ).sub_const 3).const_mul (-κ)
    have h2 := h1.exp
    refine h2.deriv.trans ?_
    change Real.exp (-κ * (θ - 3)) * -κ = -κ * Real.exp (-κ * (θ - 3))
    ring
  rw [expE, d1_ofReal, h, map_mul]; rfl

/-- **For `θ ≥ 3` the Jost solution is `e^{-κ(θ-3)}`.** -/
theorem Jo_tail (κ μ : ℝ) {θ : ℝ} (hθ : 3 ≤ θ) : Jo κ μ θ = expE κ θ := by
  have h := ode2_right (u := Jo κ μ - expE κ) (s₀ := 3) (M := κ ^ 2) (sq_nonneg κ) (fun t ht => ?_)
    ?_ ?_ hθ
  · exact sub_eq_zero.1 h
  · have hz : |t| ≤ 2 ∨ 3 ≤ |t| := Or.inr (by rw [abs_of_nonneg (by linarith)]; exact ht)
    have e : d1 (d1 (Jo κ μ - expE κ)) t = ((κ ^ 2 : ℝ) : ℂ) * (Jo κ μ - expE κ) t := by
      rw [map_sub, map_sub, Jo_ode, d1_expE, d1_const_mul, d1_expE]
      change qJ κ μ t * Jo κ μ t - ((-κ : ℝ) : ℂ) * (((-κ : ℝ) : ℂ) * expE κ t) = _ * (Jo κ μ t - expE κ t)
      rw [qJ_apply, Vp_zero hz]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg κ)]
  · change Jo κ μ 3 - expE κ 3 = 0
    rw [Jo_three, expE_apply]; simp
  · rw [map_sub, d1_expE]
    change d1 (Jo κ μ) 3 - ((-κ : ℝ) : ℂ) * expE κ 3 = 0
    rw [d1_Jo_three, expE_apply]; simp

end MHD
