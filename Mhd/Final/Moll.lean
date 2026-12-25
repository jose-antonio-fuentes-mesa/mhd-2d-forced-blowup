/-
Section 9.4 of the paper: the mollifier `𝐒 = 𝐒_t 𝐒_{x₁} 𝐒_{x₂}`, `𝐒_e = 1 - (1 - S_e)^R` (Lemma 9.2).
-/
import Mhd.Final.Forces

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### The kernel -/

/-- A bump function. -/
def bump : SF ℝ ℝ := cut (1 / 8) (1 / 4)

theorem bump_nonneg (s : ℝ) : 0 ≤ bump s := Real.smoothTransition.nonneg _
theorem bump_zero {s : ℝ} (h : 1 / 4 ≤ |s|) : bump s = 0 := cut_eq_zero (by norm_num) (by norm_num) h
theorem bump_one {s : ℝ} (h : |s| ≤ 1 / 8) : bump s = 1 := cut_eq_one (by norm_num) (by norm_num) h
theorem bump_neg (s : ℝ) : bump (-s) = bump s := cut_neg _ _ _

/-- The integral of the bump function. -/
def bmass : ℝ := ∫ s in (-(1 / 2) : ℝ)..(1 / 2), bump s

theorem bmass_pos : 0 < bmass := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (⇑bump) volume a b := fun a b => bump.continuous.intervalIntegrable _ _
  have h1 : (∫ s in (-(1 / 2) : ℝ)..(-(1 / 8)), bump s) + (∫ s in (-(1 / 8) : ℝ)..(1 / 8), bump s) +
      (∫ s in (1 / 8 : ℝ)..(1 / 2), bump s) = bmass := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]; rfl
  have h2 : 0 ≤ ∫ s in (-(1 / 2) : ℝ)..(-(1 / 8)), bump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => bump_nonneg s
  have h3 : 0 ≤ ∫ s in (1 / 8 : ℝ)..(1 / 2), bump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => bump_nonneg s
  have h4 : ∫ s in (-(1 / 8) : ℝ)..(1 / 8), bump s = 1 / 4 := by
    have : ∫ s in (-(1 / 8) : ℝ)..(1 / 8), bump s = ∫ _ in (-(1 / 8) : ℝ)..(1 / 8), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by norm_num)] at hs
      exact bump_one (abs_le.2 ⟨hs.1, hs.2⟩)
    rw [this, intervalIntegral.integral_const]; norm_num
  linarith

/-- The kernel `β`, an even function with integral `1` supported in `|s| ≤ 1/4`. -/
def bet : SF ℝ ℝ := const bmass⁻¹ * bump

theorem bet_apply (s : ℝ) : bet s = bmass⁻¹ * bump s := rfl
theorem bet_zero {s : ℝ} (h : 1 / 4 ≤ |s|) : bet s = 0 := by rw [bet_apply, bump_zero h, mul_zero]
theorem bet_neg (s : ℝ) : bet (-s) = bet s := by rw [bet_apply, bet_apply, bump_neg]

theorem integral_bet : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), bet s = 1 := by
  simp only [bet_apply]
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ bmass_pos.ne'

theorem itd_bet_zero (n : ℕ) {s : ℝ} (h : 1 / 4 < |s|) : itd n bet s = 0 := by
  have ho : IsOpen {y : ℝ | 1 / 4 < |y|} := isOpen_lt continuous_const continuous_abs
  have e : ⇑bet =ᶠ[𝓝 s] ⇑(const 0 : SF ℝ ℝ) := by
    filter_upwards [ho.mem_nhds h] with y hy using bet_zero (le_of_lt hy)
  rw [(itd_congr e n).eq_of_nhds, itd_zero']

theorem exists_bound_bet (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |itd n bet s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-(1 / 4) : ℝ)) (b := 1 / 4)).exists_bound_of_continuousOn
    (itd n bet).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : 1 / 4 < |s|
  · rw [itd_bet_zero n hs, abs_zero]; exact le_max_right _ _
  · exact (hB s (abs_le.1 (not_lt.1 hs))).trans (le_max_left _ _)

/-- The bounds of the derivatives of the kernel, increasing in the order. -/
def bB (n : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), (exists_bound_bet i).choose

theorem one_le_bB (n : ℕ) : 1 ≤ bB n := by
  have : 0 ≤ ∑ i ∈ Finset.range (n + 1), (exists_bound_bet i).choose :=
    Finset.sum_nonneg fun i _ => (exists_bound_bet i).choose_spec.1
  rw [bB]; linarith

theorem abs_itd_bet_le {n m : ℕ} (h : n ≤ m) (s : ℝ) : |itd n bet s| ≤ bB m := by
  have h1 := (exists_bound_bet n).choose_spec.2 s
  have h2 : (exists_bound_bet n).choose ≤ ∑ i ∈ Finset.range (m + 1), (exists_bound_bet i).choose :=
    Finset.single_le_sum (f := fun i => (exists_bound_bet i).choose)
      (fun i _ => (exists_bound_bet i).choose_spec.1) (Finset.mem_range.2 (by omega))
  rw [bB]; linarith

/-- The scaled kernel `ε⁻¹β(s/ε)`. -/
def mk (ε : ℝ) : SF ℝ ℝ := const ε⁻¹ * comp (fun t => ε⁻¹ * (t - 0) + 0) (by fun_prop) bet

theorem mk_apply (ε s : ℝ) : mk ε s = ε⁻¹ * bet (ε⁻¹ * s) := by
  change ε⁻¹ * bet (ε⁻¹ * (s - 0) + 0) = _
  rw [sub_zero, add_zero]

theorem itd_mk (ε : ℝ) (n : ℕ) (s : ℝ) : itd n (mk ε) s = ε⁻¹ ^ (n + 1) * itd n bet (ε⁻¹ * s) := by
  have key : itd n (mk ε) = const (ε⁻¹ ^ (n + 1)) * comp (fun t => ε⁻¹ * (t - 0) + 0) (by fun_prop) (itd n bet) := by
    induction n with
    | zero => rw [zero_add, pow_one]; rfl
    | succ n ih =>
      rw [itd_succ, ih, d1, D_mul, D_const, mul_zero, add_zero]
      have := d1_comp_affine ε⁻¹ 0 0 (itd n bet)
      rw [d1] at this
      rw [this, itd_succ, ← mul_assoc, ← map_mul, pow_succ]; rfl
  rw [key]
  change ε⁻¹ ^ (n + 1) * itd n bet (ε⁻¹ * (s - 0) + 0) = _
  rw [sub_zero, add_zero]

theorem itd_mk_end {ε : ℝ} (hε : 0 < ε) (n : ℕ) : itd n (mk ε) (ε / 2) = 0 ∧ itd n (mk ε) (-(ε / 2)) = 0 := by
  constructor
  · have : ε⁻¹ * (ε / 2) = 1 / 2 := by field_simp
    rw [itd_mk, this, itd_bet_zero n (by rw [abs_of_pos (by norm_num)]; norm_num), mul_zero]
  · have : ε⁻¹ * -(ε / 2) = -(1 / 2) := by field_simp
    rw [itd_mk, this, itd_bet_zero n (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num), mul_zero]

theorem abs_itd_mk_le {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (h : n ≤ m) (s : ℝ) :
    |itd n (mk ε) s| ≤ ε⁻¹ ^ (n + 1) * bB m := by
  rw [itd_mk, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hε) _)]
  exact mul_le_mul_of_nonneg_left (abs_itd_bet_le h _) (pow_pos (inv_pos.2 hε) _).le

theorem integral_mk {ε : ℝ} (hε : 0 < ε) : ∫ s in (-(ε / 2))..(ε / 2), mk ε s = 1 := by
  simp only [mk_apply]
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := -(ε / 2)) (b := ε / 2) (fun s => bet s)
    (inv_pos.2 hε).ne'
  have e1 : ε⁻¹ * -(ε / 2) = -(1 / 2) := by field_simp
  have e2 : ε⁻¹ * (ε / 2) = 1 / 2 := by field_simp
  rw [h, e1, e2, integral_bet, smul_eq_mul, mul_one, inv_inv, inv_mul_cancel₀ hε.ne']

/-! ### The operators on functions of `(t, x)` -/

/-- The operators `∂_e^n S_e`, up to the sign. -/
def kK (ε : ℝ) (e : Fin 3) (n : ℕ) (F : SF3 ℂ) : SF3 ℂ :=
  kerOp e (-(ε / 2)) (ε / 2) (SF.ofReal (itd n (mk ε))) F

theorem kK_apply (ε : ℝ) (e : Fin 3) (n : ℕ) (F : SF3 ℂ) (p : Pt 3) : kK ε e n F p =
    ∫ s in (-(ε / 2))..(ε / 2), ((itd n (mk ε) s : ℝ) : ℂ) * F (p + s • Pi.single e (1 : ℝ)) := rfl

theorem kK_add (ε : ℝ) (e : Fin 3) (n : ℕ) (F G : SF3 ℂ) : kK ε e n (F + G) = kK ε e n F + kK ε e n G :=
  kerOp_add _ _ _ _ _ _
theorem kK_const_mul (ε : ℝ) (e : Fin 3) (n : ℕ) (c : ℂ) (F : SF3 ℂ) : kK ε e n (const c * F) = const c * kK ε e n F :=
  kerOp_const_mul _ _ _ _ _ _
theorem kK_neg (ε : ℝ) (e : Fin 3) (n : ℕ) (F : SF3 ℂ) : kK ε e n (-F) = -kK ε e n F := by
  have := kK_const_mul ε e n (-1) F
  rwa [map_neg, map_one, neg_one_mul, neg_one_mul] at this
theorem kK_sub (ε : ℝ) (e : Fin 3) (n : ℕ) (F G : SF3 ℂ) : kK ε e n (F - G) = kK ε e n F - kK ε e n G := by
  rw [sub_eq_add_neg, kK_add, kK_neg, ← sub_eq_add_neg]
theorem pd_kK (ε : ℝ) (e : Fin 3) (n : ℕ) (F : SF3 ℂ) (j : Fin 3) : pd j (kK ε e n F) = kK ε e n (pd j F) :=
  pd_kerOp _ _ _ _ _ _

theorem hasDerivAt_line (F : SF3 ℂ) (e : Fin 3) (p : Pt 3) (s : ℝ) :
    HasDerivAt (fun s : ℝ => F (p + s • (Pi.single e (1 : ℝ) : Pt 3))) (pd e F (p + s • (Pi.single e (1 : ℝ) : Pt 3))) s := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • (Pi.single e (1 : ℝ) : Pt 3)) (Pi.single e (1 : ℝ) : Pt 3) s := by
    simpa using ((hasDerivAt_id' s).smul_const (Pi.single e (1 : ℝ) : Pt 3)).const_add p
  exact (F.differentiableAt _).hasFDerivAt.comp_hasDerivAt s h1

theorem cont_line (F : SF3 ℂ) (e : Fin 3) (p : Pt 3) :
    Continuous fun s : ℝ => F (p + s • (Pi.single e (1 : ℝ) : Pt 3)) := by
  have h1 : Continuous fun s : ℝ => p + s • (Pi.single e (1 : ℝ) : Pt 3) := by fun_prop
  exact F.continuous.comp h1

/-- Integration by parts. -/
theorem pd_kK_self {ε : ℝ} (hε : 0 < ε) (e : Fin 3) (n : ℕ) (F : SF3 ℂ) :
    pd e (kK ε e n F) = -kK ε e (n + 1) F := by
  rw [pd_kK]
  ext p
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -(ε / 2)) (b := ε / 2)
    (u := fun s => (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ) s) (u' := fun s => d1 (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ) s)
    (v := fun s => F (p + s • (Pi.single e (1 : ℝ) : Pt 3)))
    (v' := fun s => pd e F (p + s • (Pi.single e (1 : ℝ) : Pt 3)))
    (fun s _ => (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ).hasDerivAt s) (fun s _ => hasDerivAt_line F e p s)
    ((d1 (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ)).continuous.intervalIntegrable _ _)
    ((cont_line _ e p).intervalIntegrable _ _)
  obtain ⟨z1, z2⟩ := itd_mk_end hε n
  have e1 : (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ) (ε / 2) = 0 := by
    change ((itd n (mk ε) (ε / 2) : ℝ) : ℂ) = 0; rw [z1]; simp
  have e2 : (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ) (-(ε / 2)) = 0 := by
    change ((itd n (mk ε) (-(ε / 2)) : ℝ) : ℂ) = 0; rw [z2]; simp
  have h2 : kK ε e n (pd e F) p = _ := h
  rw [h2]
  change (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ) (ε / 2) * _ - (SF.ofReal (itd n (mk ε)) : SF ℝ ℂ) (-(ε / 2)) * _ - _ = _
  rw [e1, e2, zero_mul, zero_mul, sub_zero, zero_sub, d1_ofReal, ← itd_succ]
  rfl

/-- The operators are bounded in the supremum norm. -/
theorem norm_kK_le {ε : ℝ} (hε : 0 < ε) (e : Fin 3) {n m : ℕ} (hnm : n ≤ m) {F : SF3 ℂ} {K : ℝ}
    (h : ∀ q, ‖F q‖ ≤ K) (p : Pt 3) : ‖kK ε e n F p‖ ≤ ε⁻¹ ^ n * bB m * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
  have hB : 0 ≤ bB m := zero_le_one.trans (one_le_bB m)
  have hi := inv_pos.2 hε
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(ε / 2)) (b := ε / 2)
    (C := ε⁻¹ ^ (n + 1) * bB m * K)
    (f := fun s => ((itd n (mk ε) s : ℝ) : ℂ) * F (p + s • (Pi.single e (1 : ℝ) : Pt 3))) fun s _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_itd_mk_le hε hnm s) (h _) (norm_nonneg _) (by positivity)
  rw [kK_apply]
  refine h1.trans (le_of_eq ?_)
  have e1 : |ε / 2 - -(ε / 2)| = ε := by rw [abs_of_pos (by linarith)]; ring
  rw [e1, pow_succ]; field_simp

/-- `S_e` leaves the constants invariant, locally. -/
theorem kK_const {ε : ℝ} (hε : 0 < ε) (e : Fin 3) {F : SF3 ℂ} {c : ℂ} {p : Pt 3}
    (h : ∀ s : ℝ, |s| ≤ ε / 2 → F (p + s • (Pi.single e (1 : ℝ) : Pt 3)) = c) : kK ε e 0 F p = c := by
  rw [kK_apply]
  have h1 : ∫ s in (-(ε / 2))..(ε / 2), ((itd 0 (mk ε) s : ℝ) : ℂ) * F (p + s • (Pi.single e (1 : ℝ) : Pt 3)) =
      ∫ s in (-(ε / 2))..(ε / 2), ((mk ε s : ℝ) : ℂ) * c := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    change ((mk ε s : ℝ) : ℂ) * F _ = _
    rw [h s (abs_le.2 ⟨hs.1, hs.2⟩)]
  rw [h1, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_mk hε]
  simp

/-- `1 - S_e` gains a factor `ε`. -/
theorem norm_sub_kK_le {ε : ℝ} (hε : 0 < ε) (e : Fin 3) {F : SF3 ℂ} {M : ℝ} (h : ∀ q, ‖pd e F q‖ ≤ M) (p : Pt 3) :
    ‖(F - kK ε e 0 F) p‖ ≤ bB 0 * ε * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  have hB : 0 ≤ bB 0 := zero_le_one.trans (one_le_bB 0)
  have hi := inv_pos.2 hε
  have hc : IntervalIntegrable (fun s => ((mk ε s : ℝ) : ℂ) * F p) volume (-(ε / 2)) (ε / 2) :=
    ((Complex.continuous_ofReal.comp (mk ε).continuous).mul continuous_const).intervalIntegrable _ _
  have hc' : IntervalIntegrable (fun s => ((mk ε s : ℝ) : ℂ) * F (p + s • (Pi.single e (1 : ℝ) : Pt 3))) volume
      (-(ε / 2)) (ε / 2) :=
    ((Complex.continuous_ofReal.comp (mk ε).continuous).mul (cont_line F e p)).intervalIntegrable _ _
  have e1 : (F - kK ε e 0 F) p = ∫ s in (-(ε / 2))..(ε / 2),
      ((mk ε s : ℝ) : ℂ) * (F p - F (p + s • (Pi.single e (1 : ℝ) : Pt 3))) := by
    have h2 : F p = ∫ s in (-(ε / 2))..(ε / 2), ((mk ε s : ℝ) : ℂ) * F p := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_mk hε]; simp
    change F p - kK ε e 0 F p = _
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hc hc', ← h2]; rfl
  rw [e1]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(ε / 2)) (b := ε / 2)
    (C := ε⁻¹ * bB 0 * (ε * M))
    (f := fun s => ((mk ε s : ℝ) : ℂ) * (F p - F (p + s • (Pi.single e (1 : ℝ) : Pt 3)))) fun s hs => by
      rw [uIoc_of_le (by linarith)] at hs
      have hs' : |s| ≤ ε := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := M) (s := univ) (x := s) (y := 0)
        (f := fun s : ℝ => F (p + s • (Pi.single e (1 : ℝ) : Pt 3)))
        (fun s _ => (hasDerivAt_line F e p s).differentiableAt)
        (fun s _ => by rw [(hasDerivAt_line F e p s).deriv]; exact h _) convex_univ (mem_univ _) (mem_univ _)
      rw [zero_smul, add_zero, zero_sub, norm_neg, Real.norm_eq_abs] at h3
      have h4 := abs_itd_mk_le hε (le_refl 0) s
      rw [zero_add, pow_one] at h4
      have h5 : ‖F p - F (p + s • (Pi.single e (1 : ℝ) : Pt 3))‖ ≤ ε * M :=
        h3.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs' hM)
      exact mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
  refine h1.trans (le_of_eq ?_)
  have e2 : |ε / 2 - -(ε / 2)| = ε := by rw [abs_of_pos (by linarith)]; ring
  rw [e2]; field_simp

end MHD
