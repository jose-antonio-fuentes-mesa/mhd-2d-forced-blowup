/-
Operators in the variable `θ` on functions supported in `|θ| ≤ 3`: multiplication by functions of `θ`
which are bounded on `|θ| ≤ 4` uniformly in the configuration, and primitives.
-/
import Mhd.Stage2.StreamL

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- Functions of `θ` with all the derivatives bounded on `|θ| ≤ 4`, uniformly in the configuration. -/
def UB (f : Config k → SF ℝ ℂ) : Prop :=
  ∀ n, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ C in ev k, ∀ θ, |θ| ≤ 4 → ‖itd n (f C) θ‖ ≤ B

theorem itd_zero' {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (x : ℝ) : itd n (const 0 : SF ℝ 𝕜) x = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [itd_const_succ]; rfl

theorem UB.mul {f g : Config k → SF ℝ ℂ} (hf : UB f) (hg : UB g) : UB (fun C => f C * g C) := by
  intro n
  choose A hA0 hA using hf
  choose B hB0 hB using hg
  set M := ∑ i ∈ Finset.range (n + 1), A i
  set M' := ∑ i ∈ Finset.range (n + 1), B i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hA0 i
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun i _ => hB0 i
  have e1 : ∀ᶠ C in ev k, ∀ i ∈ Finset.range (n + 1), ∀ θ, |θ| ≤ 4 → ‖itd i (f C) θ‖ ≤ A i := by
    rw [Finset.eventually_all]; intro i _; exact hA i
  have e2 : ∀ᶠ C in ev k, ∀ i ∈ Finset.range (n + 1), ∀ θ, |θ| ≤ 4 → ‖itd i (g C) θ‖ ≤ B i := by
    rw [Finset.eventually_all]; intro i _; exact hB i
  refine ⟨2 ^ n * M * M', by positivity, ?_⟩
  filter_upwards [e1, e2] with C h1 h2 θ hθ
  have := norm_itd_mul_le (f := f C) (g := g C) (t := θ) (n := n) (A := M) (B := M') (c := 1) hM zero_le_one
    (fun a ha => by
      rw [one_pow, mul_one]
      have hm : a ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      exact (h1 a hm θ hθ).trans (Finset.single_le_sum (f := A) (fun i _ => hA0 i) hm))
    (fun b hb => by
      rw [one_pow, mul_one]
      have hm : b ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      exact (h2 b hm θ hθ).trans (Finset.single_le_sum (f := B) (fun i _ => hB0 i) hm))
  rwa [one_pow, mul_one] at this

theorem UB.of_fixed (f : SF ℝ ℂ) : UB (fun _ : Config k => f) := by
  intro n
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (itd n f).continuous.continuousOn
  exact ⟨max B 0, le_max_right _ _, Eventually.of_forall fun C θ hθ =>
    (hB θ (abs_le.1 hθ)).trans (le_max_left _ _)⟩

theorem itd_conj (n : ℕ) (f : SF ℝ ℂ) : itd n (SF.conj f) = SF.conj (itd n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [itd_succ, ih, d1_conj, itd_succ]

theorem itd_rfR (n : ℕ) (f : SF ℝ ℂ) : itd n (rfR f) = const ((-1) ^ n) * rfR (itd n f) := by
  induction n with
  | zero => rw [pow_zero, map_one, one_mul]; rfl
  | succ n ih => rw [itd_succ, ih, d1_const_mul, d1_rfR, itd_succ, pow_succ, map_mul, map_neg, map_one]; ring

/-- The function `conj f(-θ)`. -/
def cr (f : SF ℝ ℂ) : SF ℝ ℂ := SF.conj (rfR f)

theorem norm_itd_cr (n : ℕ) (f : SF ℝ ℂ) (θ : ℝ) : ‖itd n (cr f) θ‖ = ‖itd n f (-θ)‖ := by
  rw [cr, itd_conj, itd_rfR]
  change ‖(starRingEnd ℂ) ((-1) ^ n * itd n f (-θ))‖ = _
  rw [RCLike.norm_conj, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem UB.cr {f : Config k → SF ℝ ℂ} (hf : UB f) : UB (fun C => MHD.cr (f C)) := by
  intro n
  obtain ⟨B, h0, hB⟩ := hf n
  refine ⟨B, h0, ?_⟩
  filter_upwards [hB] with C hC θ hθ
  rw [norm_itd_cr]; exact hC _ (by rwa [abs_neg])

theorem UB.deriv {f : Config k → SF ℝ ℂ} (hf : UB f) : UB (fun C => d1 (f C)) := by
  intro n
  obtain ⟨B, h0, hB⟩ := hf (n + 1)
  refine ⟨B, h0, ?_⟩
  filter_upwards [hB] with C hC θ hθ
  rw [← itd_succ']; exact hC θ hθ

/-! ### Multiplication -/

/-- Functions that vanish for `|θ| > 3` in the second stage. -/
def Van3 (C : Config k) (F : Prof) : Prop := ∀ t x y θ : ℝ, t ∈ J2 C → 3 < |θ| → F ![t, x, y, θ] = 0

theorem isOpen_J2 (C : Config k) : IsOpen {q : Pt 4 | q 0 ∈ J2 C} := isOpen_Ioo.preimage (continuous_apply 0)

theorem Van3.mul_left {C : Config k} {F : Prof} (h : Van3 C F) (G : Prof) : Van3 C (G * F) :=
  fun t x y θ ht hθ => by rw [coe_mul, Pi.mul_apply, h t x y θ ht hθ, mul_zero]

section Classes

variable {b d : ℤ} {F : Fam k 4 ℂ} {f : Config k → SF ℝ ℂ}

theorem isO_lift3_cut (hf : UB f) {J : Config k → Set ℝ} {s : ℕ} :
    IsO (fr4 J s) (fun C => (lift 3 (f C * SF.ofReal (cut 3 4)) : Prof)) (Wt 0 one1) := by
  have hU := hf.mul (UB.of_fixed (k := k) (SF.ofReal (cut 3 4)))
  refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun n => ?_
  obtain ⟨B, hB0, hB⟩ := hU n
  refine ⟨1, ?_⟩
  filter_upwards [hB, ev_const_le_L (k := k) B] with C h1 h2 p _
  have hc : (fr4 (k := k) J s).cost C 3 = 1 := rfl
  rw [hc, one_pow, one_mul, Wt_one, zpow_zero, mul_one, pow_one]
  refine le_trans ?_ h2
  by_cases hθ : |p 3| ≤ 4
  · exact h1 _ hθ
  · have ho : IsOpen {y : ℝ | 4 < |y|} := isOpen_lt continuous_const continuous_abs
    have e : ⇑(f C * SF.ofReal (cut 3 4) : SF ℝ ℂ) =ᶠ[𝓝 (p 3)] ⇑(const 0 : SF ℝ ℂ) := by
      filter_upwards [ho.mem_nhds (not_le.1 hθ)] with y hy
      change f C y * ((cut 3 4 y : ℝ) : ℂ) = 0
      rw [cut_eq_zero (by norm_num) (by norm_num) (le_of_lt hy)]; simp
    rw [(itd_congr e n).eq_of_nhds, itd_zero', norm_zero]; exact hB0

/-- Multiplication by a function of `θ`. -/
theorem IsO.lift3_mul (hf : UB f) (hF : IsO F2 F (Wt b one1)) (hv : ∀ᶠ C in ev k, Van3 C (F C)) :
    IsO F2 (fun C => lift 3 (f C) * F C) (Wt b one1) := by
  refine ((isO_lift3_cut hf).coef_mul hF (d := b) (by linarith)).congr ?_
  filter_upwards [hv] with C h1 p hp
  filter_upwards [(isOpen_J2 C).mem_nhds hp.1] with q hq
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  change f C θ * ((cut 3 4 θ : ℝ) : ℂ) * F C _ = f C θ * F C _
  by_cases hθ : |θ| ≤ 3
  · rw [cut_eq_one (by norm_num) (by norm_num) hθ]; push_cast; ring
  · rw [h1 t x y θ hq (not_le.1 hθ)]; ring

/-- The weight `1` on `|θ| ≤ 3` and `0` outside. -/
def w3 : Weight k 4 := fun _ p => if |p 3| ≤ 3 then 1 else 0

theorem IsO.toW3 (hF : IsO F2 F (Wt b one1)) (hv : ∀ᶠ C in ev k, Van3 C (F C)) : IsO F2 F (Wt b w3) := by
  intro w
  obtain ⟨N, hN⟩ := hF w
  refine ⟨N, ?_⟩
  filter_upwards [hN, hv] with C h1 h2 p hp
  by_cases hθ : |p 3| ≤ 3
  · refine (h1 p hp).trans (le_of_eq ?_)
    rw [Wt, Wt, w3, ite_eq_left hθ]; rfl
  · have o3 : IsOpen {q : Pt 4 | 3 < |q 3|} := isOpen_lt continuous_const (continuous_apply 3).abs
    have ho : IsOpen {q : Pt 4 | q 0 ∈ J2 C ∧ 3 < |q 3|} := (isOpen_J2 C).inter o3
    have e : ⇑(F C) =ᶠ[𝓝 p] ⇑(0 : Prof) := by
      filter_upwards [ho.mem_nhds ⟨hp.1, not_le.1 hθ⟩] with q hq
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
      exact h2 t x y θ hq.1 hq.2
    rw [(pdw_congr_of_eventuallyEq e w).eq_of_nhds, pdw_zero]
    simp only [coe_zero, Pi.zero_apply, norm_zero, Wt, w3, ite_eq_right hθ, mul_zero, le_refl]

theorem intervalIntegrable_ind3 (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => if |s| ≤ 3 then (1 : ℝ) else 0) volume a b := by
  have h : (fun s : ℝ => if |s| ≤ 3 then (1 : ℝ) else 0) = (Icc (-3 : ℝ) 3).indicator fun _ => 1 := by
    funext s
    by_cases hs : |s| ≤ 3
    · rw [ite_eq_left hs, indicator_of_mem (abs_le.1 hs)]
    · rw [ite_eq_right hs, indicator_of_notMem fun h => hs (abs_le.2 h)]
  rw [h, intervalIntegrable_iff]
  exact ((integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).integrableOn

theorem abs_integral_ind3 (a θ : ℝ) :
    |∫ s in a..θ, (if |s| ≤ 3 then (1 : ℝ) else 0)| ≤ 6 := by
  -- the integrand vanishes outside of `[-3, 3]`
  have key : ∀ {c d : ℝ}, c ≤ d → ∫ s in c..d, (if |s| ≤ 3 then (1 : ℝ) else 0) ≤ 6 := by
    intro c d hcd
    have h : (fun s : ℝ => if |s| ≤ 3 then (1 : ℝ) else 0) = (Icc (-3 : ℝ) 3).indicator fun _ => 1 := by
      funext s
      by_cases hs : |s| ≤ 3
      · rw [ite_eq_left hs, indicator_of_mem (abs_le.1 hs)]
      · rw [ite_eq_right hs, indicator_of_notMem fun h => hs (abs_le.2 h)]
    rw [h, intervalIntegral.integral_of_le hcd]
    refine (setIntegral_le_integral ((integrableOn_const
      (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      (Eventually.of_forall fun t => indicator_nonneg (fun _ _ => zero_le_one) t)).trans ?_
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Icc]
    norm_num
  have h0 : ∀ {c d : ℝ}, c ≤ d → 0 ≤ ∫ s in c..d, (if |s| ≤ 3 then (1 : ℝ) else 0) := fun h =>
    intervalIntegral.integral_nonneg h fun s _ => by split_ifs <;> norm_num
  rcases le_total a θ with h | h
  · rw [abs_of_nonneg (h0 h)]; exact key h
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg (h0 h)]; exact key h

/-- Primitives in `θ` of functions supported in `|θ| ≤ 3`. -/
theorem IsO.prim3 (hF : IsO F2 F (Wt b one1)) (hv : ∀ᶠ C in ev k, Van3 C (F C)) (a : ℝ) :
    IsO F2 (fun C => SF.prim 3 a (F C)) (Wt b one1) := by
  have hup : ∀ (p : Pt 4) (x : ℝ), (Function.update p 3 x) 3 = x := fun p x => Function.update_self _ _ _
  have e : ∀ (C : Config k) (p : Pt 4) (s : ℝ), Wt b w3 C (Function.update p 3 s) =
      C.Λ ^ b * (if |s| ≤ 3 then (1 : ℝ) else 0) := fun C p s => by rw [Wt, w3, hup]
  refine (hF.toW3 hv).prim (Eventually.of_forall fun C p hp s _ => ?_)
    (Eventually.of_forall fun C p _ => ?_) ⟨1, ?_⟩ (.of_le (Eventually.of_forall fun C p _ => ?_))
  · refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide)]; exact hp.1
    · rw [Function.update_of_ne (by decide)]; exact hp.2.1
    · rw [Function.update_of_ne (by decide)]; exact hp.2.2
  · simp only [e]; exact (intervalIntegrable_ind3 _ _).const_mul _
  · filter_upwards [ev_const_le_L (k := k) 6] with C hC p _
    have hz := Λz_pos C b
    simp only [e]
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hz, Wt_one, pow_one]
    calc _ ≤ C.Λ ^ b * 6 := by gcongr; exact abs_integral_ind3 _ _
      _ ≤ C.Λ ^ b * C.L := by gcongr
      _ = _ := by ring
  · have hc : (F2 (k := k)).cost C 3 = 1 := rfl
    rw [hc, one_mul, Wt, Wt_one, w3]
    have hz := (Λz_pos C b).le
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact hz

end Classes

/-! ### The exponential tail -/

/-- The one-sided cut-off `s(L - θ)`: `1` for `θ ≤ L - 1`, `0` for `θ ≥ L`. -/
def kpl (L : ℝ) : SF ℝ ℂ := SF.ofReal (stA (-1) 0 L)

theorem kpl_apply (L θ : ℝ) : kpl L θ = ((stF (L - θ) : ℝ) : ℂ) := by
  change ((stF (-1 * (θ - 0) + L) : ℝ) : ℂ) = _
  congr 2; ring

/-- The error `2χ'y' + χ''y` made when a solution `y` is cut off. -/
def gcut (χ y : SF ℝ ℂ) : SF ℝ ℂ := const 2 * d1 χ * d1 y + d1 (d1 χ) * y

theorem itd_expE (κ : ℝ) (n : ℕ) : itd n (expE κ) = const (((-κ) ^ n : ℝ) : ℂ) * expE κ := by
  induction n with
  | zero => rw [pow_zero, Complex.ofReal_one, map_one, one_mul]; rfl
  | succ n ih => rw [itd_succ, ih, d1_const_mul, d1_expE, ← mul_assoc, ← map_mul, pow_succ]; push_cast; rfl

theorem d1_kpl_zero {L θ : ℝ} (h : θ < L - 1 ∨ L < θ) : ⇑(d1 (kpl L)) =ᶠ[𝓝 θ] ⇑(const 0 : SF ℝ ℂ) := by
  have key : ∀ c : ℂ, ⇑(kpl L) =ᶠ[𝓝 θ] ⇑(const c : SF ℝ ℂ) → ⇑(d1 (kpl L)) =ᶠ[𝓝 θ] ⇑(const 0 : SF ℝ ℂ) := by
    intro c hc
    have h1 := D_congr_of_eventuallyEq hc (1 : ℝ)
    rw [D_const] at h1
    have e : (const 0 : SF ℝ ℂ) = 0 := map_zero _
    rw [e]; exact h1
  rcases h with h | h
  · refine key 1 ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [kpl_apply, stF_one (by linarith [mem_Iio.1 hy])]; simp
  · refine key 0 ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [kpl_apply, stF_zero (by linarith [mem_Ioi.1 hy])]; simp

theorem itd_ofReal (n : ℕ) (f : SF ℝ ℝ) : itd n (SF.ofReal f : SF ℝ ℂ) = SF.ofReal (itd n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [itd_succ, ih, d1_ofReal, itd_succ]

theorem norm_itd_kpl {B : ℕ → ℝ} (hB : ∀ n x, |itd n stF x| ≤ B n) (n : ℕ) (L θ : ℝ) :
    ‖itd n (kpl L) θ‖ ≤ B n := by
  rw [kpl, itd_ofReal, itd_stA]
  change ‖(((-1) ^ n * itd n stF _ : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hB n _

/-- **The cut-off of an exponential tail is negligible.** -/
theorem negl_tail {a : Config k → ℝ} {y : Config k → SF ℝ ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : ∀ C, c1 ≤ a C)
    (haK : ∀ C, a C ≤ K) (hy : ∀ C θ, 3 ≤ θ → y C θ = expE (a C) θ) (n m : ℕ) :
    ∀ᶠ C in ev k, ∀ θ, ‖itd n (gcut (kpl C.L) (y C)) θ‖ ≤ (C.Λ ^ m)⁻¹ := by
  have hc1 := c1_pos
  have hc : 0 < c1 / 2 := half_pos hc1
  choose B hB0 hB using exists_bound_stF
  set M := ∑ i ∈ Finset.range (n + 1), (2 * K * B (i + 1) + B (i + 2)) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by have := hB0 (i + 1); have := hB0 (i + 2); positivity
  filter_upwards [ev_exp_le hc (m + 1), ev_const_le_L (k := k) 8,
    ev_const_le_L (k := k) (2 ^ n * M * (1 + K) ^ n)] with C h1 hL hC θ
  have hΛ := C.Λ_pos
  have hLΛ : C.L ≤ C.Λ := by
    have := C.L_pow_le_Λ (n := 1) (by have := C.hQ₁; omega)
    rwa [pow_one] at this
  by_cases hθ : C.L - 1 ≤ θ ∧ θ ≤ C.L
  · -- the tail
    have e : ⇑(gcut (kpl C.L) (y C)) =ᶠ[𝓝 θ] ⇑((const ((-(2 * a C) : ℝ) : ℂ) * d1 (kpl C.L) +
        d1 (d1 (kpl C.L))) * expE (a C) : SF ℝ ℂ) := by
      have h3 : (3 : ℝ) < θ := by linarith [hθ.1]
      have e0 : ⇑(y C) =ᶠ[𝓝 θ] ⇑(expE (a C)) := by
        filter_upwards [Ioi_mem_nhds h3] with u hu using hy C u (le_of_lt hu)
      have e1 := D_congr_of_eventuallyEq e0 (1 : ℝ)
      filter_upwards [e0, e1] with u u0 u1
      have u1' : d1 (y C) u = d1 (expE (a C)) u := u1
      change 2 * d1 (kpl C.L) u * d1 (y C) u + d1 (d1 (kpl C.L)) u * y C u =
        (((-(2 * a C) : ℝ) : ℂ) * d1 (kpl C.L) u + d1 (d1 (kpl C.L)) u) * expE (a C) u
      rw [u0, u1', d1_expE]
      change 2 * d1 (kpl C.L) u * (((-(a C) : ℝ) : ℂ) * expE (a C) u) + _ = _
      push_cast; ring
    rw [(itd_congr e n).eq_of_nhds]
    have ha0 : 0 < a C := hc1.trans_le (ha C)
    have g1 : ∀ i ≤ n, ‖itd i (const ((-(2 * a C) : ℝ) : ℂ) * d1 (kpl C.L) + d1 (d1 (kpl C.L))) θ‖ ≤
        M * (1 + K) ^ i := by
      intro i hi
      rw [itd_add, itd_const_mul, ← itd_succ', ← itd_succ', ← itd_succ']
      have h2 : ‖((-(2 * a C) : ℝ) : ℂ) * itd (i + 1) (kpl C.L) θ + itd (i + 2) (kpl C.L) θ‖ ≤
          2 * K * B (i + 1) + B (i + 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_itd_kpl hB _ _ _))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        have := haK C
        have := hB0 (i + 1)
        gcongr
        exact norm_itd_kpl hB _ _ _
      refine h2.trans ?_
      have h4 : 2 * K * B (i + 1) + B (i + 2) ≤ M :=
        Finset.single_le_sum (f := fun i => 2 * K * B (i + 1) + B (i + 2)) (fun i _ => by
          have := hB0 (i + 1); have := hB0 (i + 2); positivity) (Finset.mem_range.2 (by omega))
      exact h4.trans (le_mul_of_one_le_right hM0 (one_le_pow₀ (by linarith)))
    have g2 : ∀ i ≤ n, ‖itd i (expE (a C)) θ‖ ≤ Real.exp (-(c1 / 2 * C.L)) * (1 + K) ^ i := by
      intro i _
      rw [itd_expE]
      change ‖(((-(a C)) ^ i : ℝ) : ℂ) * ((Real.exp (-(a C) * (θ - 3)) : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        abs_neg, abs_of_pos ha0, abs_of_pos (Real.exp_pos _), mul_comm]
      have h5 : Real.exp (-(a C) * (θ - 3)) ≤ Real.exp (-(c1 / 2 * C.L)) := by
        refine Real.exp_le_exp.2 ?_
        have h6 : c1 * (C.L / 2) ≤ a C * (θ - 3) :=
          mul_le_mul (ha C) (by linarith [hθ.1]) (by linarith) ha0.le
        linarith
      have h7 : a C ≤ 1 + K := (haK C).trans (by linarith)
      gcongr
    have g3 := norm_itd_mul_le (n := n) hM0 (by linarith : 0 ≤ 1 + K) g1 g2
    refine g3.trans ?_
    calc 2 ^ n * M * Real.exp (-(c1 / 2 * C.L)) * (1 + K) ^ n
        = 2 ^ n * M * (1 + K) ^ n * Real.exp (-(c1 / 2 * C.L)) := by ring
      _ ≤ C.Λ * (C.Λ ^ (m + 1))⁻¹ := by
          have := Real.exp_pos (-(c1 / 2 * C.L))
          exact mul_le_mul (hC.trans hLΛ) h1 this.le hΛ.le
      _ = _ := by rw [pow_succ]; field_simp
  · -- away from the interval `[L - 1, L]` the function vanishes
    have h' : θ < C.L - 1 ∨ C.L < θ := by
      rw [not_and_or, not_le, not_le] at hθ; exact hθ
    have e0 := d1_kpl_zero h'
    have e1 := D_congr_of_eventuallyEq e0 (1 : ℝ)
    have e : ⇑(gcut (kpl C.L) (y C)) =ᶠ[𝓝 θ] ⇑(const 0 : SF ℝ ℂ) := by
      filter_upwards [e0, e1] with u u0 u1
      have u1' : d1 (d1 (kpl C.L)) u = 0 := by
        have h2 : d1 (d1 (kpl C.L)) u = d1 (const 0 : SF ℝ ℂ) u := u1
        rw [h2, d1, D_const]; rfl
      change 2 * d1 (kpl C.L) u * d1 (y C) u + d1 (d1 (kpl C.L)) u * y C u = 0
      rw [u0, u1']; simp
    rw [(itd_congr e n).eq_of_nhds, itd_zero', norm_zero]; positivity

/-- Functions of `θ` with negligible derivatives are negligible. -/
theorem negl_lift3 {g : Config k → SF ℝ ℂ}
    (h : ∀ n m : ℕ, ∀ᶠ C in ev k, ∀ θ, ‖itd n (g C) θ‖ ≤ (C.Λ ^ m)⁻¹) :
    Negl (fun C => (lift 3 (g C) : Prof)) := by
  intro d
  refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C d).le) fun n => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -d ≤ m := ⟨(-d).toNat, Int.self_le_toNat _⟩
  refine ⟨0, ?_⟩
  filter_upwards [h n m] with C hC p _
  have hc : (F2 (k := k)).cost C 3 = 1 := rfl
  rw [hc, one_pow, one_mul, pow_zero, one_mul, Wt_one]
  refine (hC _).trans ?_
  rw [C.inv_pow_eq]; exact Λz_le C (by linarith)

/-- The error of the cut-off on the other side. -/
theorem gcut_cr (χ y : SF ℝ ℂ) : gcut (cr χ) (cr y) = cr (gcut χ y) := by
  have h1 : ∀ f, d1 (cr f) = -cr (d1 f) := fun f => by rw [cr, d1_conj, d1_rfR, map_neg]; rfl
  have h2 : ∀ f g, cr (f * g) = cr f * cr g := fun f g => by simp only [cr, map_mul]
  have h3 : ∀ f g, cr (f + g) = cr f + cr g := fun f g => by simp only [cr, map_add]
  have h4 : cr (const 2) = const 2 := by
    ext θ
    change (starRingEnd ℂ) 2 = 2
    exact map_ofNat (starRingEnd ℂ) 2
  rw [gcut, gcut, h1, h1, map_neg, h1, h3, h2, h2, h2, h4]; ring

end MHD
