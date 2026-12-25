/-
Lemma 6.1 of the paper: propagation of weighted bounds by the model problem.
-/
import Mhd.Stage1.Model

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem hasDerivAt_e0 (F : Prof) (x y θ t : ℝ) :
    HasDerivAt (fun s : ℝ => F ![s, x, y, θ]) (pd 0 F ![t, x, y, θ]) t := by
  have h1 : HasDerivAt (fun s : ℝ => (![s, x, y, θ] : Pt 4)) (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hasDerivAt_const t x
    · simpa using hasDerivAt_const t y
    · simpa using hasDerivAt_const t θ
  exact (F.differentiableAt _).hasFDerivAt.comp_hasDerivAt t h1

/-- Transport equations in `θ`. -/
theorem transport_bound {R : Prof} {b : SF ℝ ℝ} {g : ℝ → ℝ} {a t M x y : ℝ} (hat : a ≤ t)
    (hg : IntervalIntegrable g volume a t)
    (h : ∀ s ∈ Ioc a t, ∀ θ, ‖(pd 0 R - rc (lift 0 (d1 b)) * pd 3 R : Prof) ![s, x, y, θ]‖ ≤ g s)
    (hM : ∀ θ, ‖R ![a, x, y, θ]‖ ≤ M) (θ : ℝ) :
    ‖R ![t, x, y, θ]‖ ≤ M + ∫ s in a..t, g s := by
  set β : SF ℝ ℝ := const (b t) - b with hβ
  have hd : d1 β = -d1 b := by rw [hβ, map_sub, d1, D_const, zero_sub]
  have h1 : pd 0 (shT β R) = shT β (pd 0 R - rc (lift 0 (d1 b)) * pd 3 R) := by
    have e : shT β (rc (lift 0 (d1 b))) = rc (lift 0 (d1 b)) := (Slow.rc (slow_lift _)).shT β
    rw [pd0_shT, hd, map_neg, map_neg, map_sub, map_mul, e]; ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
    (f := fun s => shT β R ![s, x, y, θ]) (f' := fun s => pd 0 (shT β R) ![s, x, y, θ])
    (fun s _ => hasDerivAt_e0 _ x y θ s)
    ((continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_e0 (pd 0 (shT β R)) x y θ s).continuousAt).intervalIntegrable _ _)
  have e1 : shT β R ![t, x, y, θ] = R ![t, x, y, θ] := by
    rw [shT_vec]
    have : β t = 0 := by change b t - b t = 0; ring
    rw [this, add_zero]
  have e2 : R ![t, x, y, θ] = shT β R ![a, x, y, θ] + ∫ s in a..t, pd 0 (shT β R) ![s, x, y, θ] := by
    rw [h2]
    simp only [e1]; ring
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [shT_vec]; exact hM _
  · refine intervalIntegral.norm_integral_le_of_norm_le hat (Eventually.of_forall fun s hs => ?_) hg
    rw [h1, shT_vec]
    exact h s hs _

namespace Config

variable {k : ℕ} (C : Config k)

/-- The function `s_j` for `j ≤ 2N`, and `0` for `j = 2N + 1`. -/
def bj (j : ℕ) : SF ℝ ℝ := if j ≤ 2 * C.N then C.sj j else 0

/-- On the interval `I_j` only the pulse number `j` acts. -/
theorem sig_eq {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (h1 : C.τ (min (j - 1) (2 * C.N)) < s)
    (h2 : j ≤ 2 * C.N → s ≤ C.τ j) :
    C.sigP s = C.kj j * d1 (C.bj j) s ∧ C.sigM s = (C.kj j)⁻¹ * d1 (C.bj j) s := by
  have h0 : ∀ i ∈ C.ixs, i ≠ j → d1 (C.sj i) s = 0 := by
    intro i hi hij
    obtain ⟨hi1, hi2⟩ := C.mem_ixs.1 hi
    refine itd_d1_sj_zero (n := 0) fun hs => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have : C.τ i ≤ C.τ (min (j - 1) (2 * C.N)) := C.τ_mono (by omega) (min_le_right _ _)
      linarith [hs.2]
    · linarith [hs.1, C.sep_τ' h hi2, h2 (by omega)]
  have key : ∀ κ : ℕ → ℝ, (∑ i ∈ C.ixs, const (κ i) * d1 (C.sj i) : SF ℝ ℝ) s = κ j * d1 (C.bj j) s := by
    intro κ
    rw [SF.sum_apply]
    have e : ∀ i, (const (κ i) * d1 (C.sj i) : SF ℝ ℝ) s = κ i * d1 (C.sj i) s := fun _ => rfl
    simp only [e]
    by_cases hjN : j ≤ 2 * C.N
    · rw [Finset.sum_eq_single_of_mem j (C.mem_ixs.2 ⟨hj, hjN⟩)
        (fun i hi hij => by rw [h0 i hi hij, mul_zero]), bj, ite_eq_left hjN]
    · rw [bj, ite_eq_right hjN, map_zero, coe_zero, Pi.zero_apply, mul_zero]
      exact Finset.sum_eq_zero fun i hi => by
        rw [h0 i hi (by have := (C.mem_ixs.1 hi).2; omega), mul_zero]
  exact ⟨key C.kj, key fun j => (C.kj j)⁻¹⟩

/-- The functions `R_± = A ± κ_j⁻¹ H`. -/
def Rpm (ε : ℝ) (j : ℕ) (A H : Prof) : Prof := A + const (((ε * (C.kj j)⁻¹ : ℝ) : ℂ)) * H

theorem Rpm_apply (ε : ℝ) (j : ℕ) (A H : Prof) (p : Pt 4) :
    C.Rpm ε j A H p = A p + ((ε * (C.kj j)⁻¹ : ℝ) : ℂ) * H p := rfl

variable {C}

theorem kinv_le (j : ℕ) : 1 + (C.kj j)⁻¹ ≤ 3 * C.L ^ 2 := by
  have h := C.kj_inv_le j
  have h2 := one_le_pow₀ C.one_le_L (n := 2)
  linarith

theorem norm_Rpm_le {ε : ℝ} (hε : |ε| = 1) (j : ℕ) {A H : Prof} {p : Pt 4} {g : ℝ} (hA : ‖A p‖ ≤ g)
    (hH : ‖H p‖ ≤ g) : ‖C.Rpm ε j A H p‖ ≤ 3 * C.L ^ 2 * g := by
  have h0 := (norm_nonneg _).trans hA
  have hκ := inv_pos.2 (C.kj_pos j)
  rw [Rpm_apply]
  calc _ ≤ ‖A p‖ + ‖((ε * (C.kj j)⁻¹ : ℝ) : ℂ) * H p‖ := norm_add_le _ _
    _ = ‖A p‖ + (C.kj j)⁻¹ * ‖H p‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_pos hκ]
    _ ≤ g + (C.kj j)⁻¹ * g := by gcongr
    _ = (1 + (C.kj j)⁻¹) * g := by ring
    _ ≤ _ := by gcongr; exact kinv_le j

/-- The estimate on one interval `I_j`. -/
theorem Sol.step {A H SA SH : Prof} (h : C.Sol A H SA SH) {j : ℕ} (hj : 1 ≤ j) {a t M x y : ℝ}
    {g : ℝ → ℝ} (ha : C.τ (min (j - 1) (2 * C.N)) ≤ a) (hat : a ≤ t) (ht : j ≤ 2 * C.N → t ≤ C.τ j)
    (hg : IntervalIntegrable g volume a t)
    (hS : ∀ s ∈ Ioc a t, ∀ θ, ‖SA ![s, x, y, θ]‖ ≤ g s ∧ ‖SH ![s, x, y, θ]‖ ≤ g s) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hM : ∀ θ, ‖C.Rpm ε j A H ![a, x, y, θ]‖ ≤ M) (θ : ℝ) :
    ‖C.Rpm ε j A H ![t, x, y, θ]‖ ≤ M + 3 * C.L ^ 2 * ∫ s in a..t, g s := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [← intervalIntegral.integral_const_mul]
  refine transport_bound (R := C.Rpm ε j A H) (b := const ε * C.bj j) hat (hg.const_mul _)
    (fun s hs θ => ?_) hM θ
  obtain ⟨g1, g2⟩ := hS s hs θ
  obtain ⟨e1, e2⟩ := C.sig_eq hj (ha.trans_lt hs.1) fun hj' => hs.2.trans (ht hj')
  have key : (pd 0 (C.Rpm ε j A H) - rc (lift 0 (d1 (const ε * C.bj j))) * pd 3 (C.Rpm ε j A H) : Prof)
      ![s, x, y, θ] = C.Rpm ε j SA SH ![s, x, y, θ] := by
    have hd : d1 (const ε * C.bj j) s = ε * d1 (C.bj j) s := by
      rw [d1, D_mul, D_const, mul_zero, add_zero]; rfl
    have hκ : ((C.kj j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (C.kj_pos j).ne'
    have a1 : pd 0 (C.Rpm ε j A H) = pd 0 A + const (((ε * (C.kj j)⁻¹ : ℝ) : ℂ)) * pd 0 H := by
      rw [Rpm, map_add, pd_mul, pd_const, mul_zero, add_zero]
    have a2 : pd 3 (C.Rpm ε j A H) = pd 3 A + const (((ε * (C.kj j)⁻¹ : ℝ) : ℂ)) * pd 3 H := by
      rw [Rpm, map_add, pd_mul, pd_const, mul_zero, add_zero]
    rw [a1, a2, h.eqA, h.eqH, Rpm_apply]
    change ((C.sigM s : ℝ) : ℂ) * pd 3 H ![s, x, y, θ] + SA ![s, x, y, θ] + ((ε * (C.kj j)⁻¹ : ℝ) : ℂ) *
      (((C.sigP s : ℝ) : ℂ) * pd 3 A ![s, x, y, θ] + SH ![s, x, y, θ]) -
      ((d1 (const ε * C.bj j) s : ℝ) : ℂ) *
        (pd 3 A ![s, x, y, θ] + ((ε * (C.kj j)⁻¹ : ℝ) : ℂ) * pd 3 H ![s, x, y, θ]) = _
    have hε2' : (ε : ℂ) * ε = 1 := by exact_mod_cast hε2
    rw [e1, e2, hd]
    push_cast
    have hκ2 : ((C.kj j : ℝ) : ℂ)⁻¹ * ((C.kj j : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hκ
    linear_combination (((C.kj j : ℝ) : ℂ)⁻¹ * ((d1 (C.bj j) s : ℝ) : ℂ) * pd 3 H ![s, x, y, θ]) *
      (-1 : ℂ) * hε2' + (ε : ℂ) * ((d1 (C.bj j) s : ℝ) : ℂ) * pd 3 A ![s, x, y, θ] * hκ2
  rw [key]
  exact norm_Rpm_le hεa j g1 g2

/-- The change of the functions `R_±` from `I_j` to `I_{j+1}`. -/
theorem Rpm_succ {A H : Prof} {j : ℕ} {p : Pt 4} {M : ℝ}
    (h : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ‖C.Rpm ε j A H p‖ ≤ M) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ‖C.Rpm ε (j + 1) A H p‖ ≤ C.rho j * M := by
  set r := C.kj j / C.kj (j + 1) with hr
  have hr0 : 0 < r := div_pos (C.kj_pos _) (C.kj_pos _)
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 1 (Or.inl rfl))
  have hκ : ((C.kj j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (C.kj_pos j).ne'
  have hκ' : ((C.kj (j + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (C.kj_pos (j + 1)).ne'
  have e : C.Rpm ε (j + 1) A H p = (((1 + r) / 2 : ℝ) : ℂ) * C.Rpm ε j A H p +
      (((1 - r) / 2 : ℝ) : ℂ) * C.Rpm (-ε) j A H p := by
    simp only [Rpm_apply, hr]
    push_cast
    field_simp
    ring
  have n1 := h ε hε
  have n2 := h (-ε) (by rcases hε with rfl | rfl <;> simp)
  rw [e]
  calc _ ≤ |(1 + r) / 2| * ‖C.Rpm ε j A H p‖ + |(1 - r) / 2| * ‖C.Rpm (-ε) j A H p‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |(1 + r) / 2| * M + |(1 - r) / 2| * M := by gcongr
    _ = (|(1 + r) / 2| + |(1 - r) / 2|) * M := by ring
    _ ≤ C.rho j * M := by
        gcongr
        rw [abs_of_pos (by linarith), rho, ← hr]
        rcases abs_cases ((1 - r) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact le_trans (by linarith) (le_max_left _ _)
        · exact le_trans (by linarith) (le_max_right _ _)

theorem rho_mul_wj {j : ℕ} (hj : j ≤ 2 * C.N) : C.rho j * C.wj j = C.wj (j + 1) := by
  rcases Nat.lt_or_ge j (2 * C.N) with h | h
  · exact C.wj_succ h
  · have : j = 2 * C.N := le_antisymm hj h
    rw [C.wj_last h, C.wj_last (by omega), rho, C.kj_last h, C.kj_last (by omega)]
    simp

/-- Every time is in one of the intervals `I_j`. -/
theorem exists_index {t : ℝ} (ht : C.τ 0 ≤ t) (hN : 1 ≤ C.N) : ∃ j, 1 ≤ j ∧ j ≤ 2 * C.N + 1 ∧
    C.τ (min (j - 1) (2 * C.N)) ≤ t ∧ (j ≤ 2 * C.N → t ≤ C.τ j) ∧ C.wf t = C.wj j := by
  classical
  by_cases h : C.tB < t
  · refine ⟨2 * C.N + 1, by omega, le_rfl, ?_, fun h' => absurd h' (by omega), ?_⟩
    · rw [min_eq_right (by omega)]; exact h.le
    · rw [C.wf_last h, C.wj_last (by omega)]
  · rw [not_lt] at h
    have hex : ∃ j, 1 ≤ j ∧ t ≤ C.τ j := ⟨2 * C.N, by omega, h⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    set j := Nat.find hex
    have hj : j ≤ 2 * C.N := Nat.find_min' hex ⟨by omega, h⟩
    rcases eq_or_lt_of_le h1 with h3 | h3
    · refine ⟨1, le_rfl, by omega, by simpa using ht, fun _ => by rw [h3]; exact h2, ?_⟩
      exact C.wf_eq le_rfl (by omega) (Or.inl rfl) (by rw [h3]; exact h2)
    · have h4 : C.τ (j - 1) < t := by
        have := Nat.find_min hex (show j - 1 < j by omega)
        rw [not_and, not_le] at this
        exact this (by omega)
      refine ⟨j, h1, by omega, ?_, fun _ => h2, C.wf_eq h1 hj (Or.inr h4) h2⟩
      rw [min_eq_left (by omega)]; exact h4.le

/-- **Lemma 6.1**, for a fixed configuration. -/
theorem Sol.propagation {A H SA SH : Prof} (h : C.Sol A H SA SH) (hN : 1 ≤ C.N) {B B₀ x y T : ℝ}
    (hS : ∀ s, C.τ 0 ≤ s → s ≤ T → ∀ θ, ‖SA ![s, x, y, θ]‖ ≤ B * (C.pf s * C.wf s) ∧
      ‖SH ![s, x, y, θ]‖ ≤ B * (C.pf s * C.wf s))
    (h0 : ∀ θ, ‖A ![C.τ 0, x, y, θ]‖ ≤ B₀ * C.wj 1 ∧ ‖H ![C.τ 0, x, y, θ]‖ ≤ B₀ * C.wj 1)
    {t : ℝ} (ht0 : C.τ 0 ≤ t) (htT : t ≤ T) (θ : ℝ) :
    ‖A ![t, x, y, θ]‖ ≤ C.wf t * (3 * C.L ^ 2 * (B₀ + B * ∫ s in C.τ 0..t, C.pf s)) ∧
      ‖H ![t, x, y, θ]‖ ≤ 2 * C.L ^ 2 * (C.wf t * (3 * C.L ^ 2 * (B₀ + B * ∫ s in C.τ 0..t, C.pf s))) := by
  set E : ℝ → ℝ := fun t => 3 * C.L ^ 2 * (B₀ + B * ∫ s in C.τ 0..t, C.pf s) with hE
  have hEadd : ∀ a t, E t = E a + 3 * C.L ^ 2 * (B * ∫ s in a..t, C.pf s) := by
    intro a t
    have := intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable_pf (C.τ 0) a)
      (C.intervalIntegrable_pf a t)
    simp only [hE, ← this]; ring
  -- the bound on each interval
  have key : ∀ j, 1 ≤ j → j ≤ 2 * C.N + 1 → ∀ t, C.τ (min (j - 1) (2 * C.N)) ≤ t →
      (j ≤ 2 * C.N → t ≤ C.τ j) → t ≤ T → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ θ,
      ‖C.Rpm ε j A H ![t, x, y, θ]‖ ≤ C.wj j * E t := by
    -- a step in the interval `I_j`
    have hstep : ∀ j, 1 ≤ j → j ≤ 2 * C.N + 1 → ∀ a, a = C.τ (min (j - 1) (2 * C.N)) →
        (∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ θ, ‖C.Rpm ε j A H ![a, x, y, θ]‖ ≤ C.wj j * E a) →
        ∀ t, a ≤ t → (j ≤ 2 * C.N → t ≤ C.τ j) → t ≤ T → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ θ,
        ‖C.Rpm ε j A H ![t, x, y, θ]‖ ≤ C.wj j * E t := by
      intro j hj hj2 a ha hMa t hat ht htT ε hε θ
      have hw : ∀ s ∈ Ioc a t, C.wf s = C.wj j := by
        intro s hs
        by_cases hj' : j ≤ 2 * C.N
        · refine C.wf_eq hj hj' (Or.inr ?_) (hs.2.trans (ht hj'))
          rw [ha, min_eq_left (by omega)] at hs
          exact hs.1
        · rw [C.wj_last (by omega)]
          refine C.wf_last ?_
          rw [ha, min_eq_right (by omega)] at hs
          exact hs.1
      have h1 := h.step (x := x) (y := y) hj ha.ge hat ht (g := fun s => B * C.wj j * C.pf s)
        ((C.intervalIntegrable_pf a t).const_mul _) (fun s hs θ => ?_) hε (hMa ε hε) θ
      · refine h1.trans (le_of_eq ?_)
        rw [intervalIntegral.integral_const_mul, hEadd a t]; ring
      · have h2 : C.τ 0 ≤ s := by
          refine le_trans ?_ hs.1.le
          rw [ha]; exact C.τ_mono (Nat.zero_le _) (min_le_right _ _)
        have := hS s h2 (hs.2.trans htT) θ
        rw [hw s hs] at this
        have e : B * (C.pf s * C.wj j) = B * C.wj j * C.pf s := by ring
        rwa [e] at this
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro hj2 t ht1 ht2 htT
      refine hstep 1 le_rfl hj2 (C.τ 0) (by simp) (fun ε hε θ => ?_) t (by simpa using ht1) ht2 htT
      have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
      refine (norm_Rpm_le hεa 1 (h0 θ).1 (h0 θ).2).trans (le_of_eq ?_)
      simp only [hE, intervalIntegral.integral_same]; ring
    | succ j hj ih =>
      intro hj2 t ht1 ht2 htT
      have hjN : j ≤ 2 * C.N := by omega
      have e : min (j + 1 - 1) (2 * C.N) = j := by omega
      rw [e] at ht1
      refine hstep (j + 1) (by omega) hj2 (C.τ j) (by rw [e]) (fun ε hε θ => ?_) t ht1 ht2 htT
      have h3 := ih (by omega) (C.τ j) (C.τ_mono (by omega) hjN) (fun _ => le_rfl) (ht1.trans htT)
      have h4 := Rpm_succ (j := j) (p := ![C.τ j, x, y, θ]) (fun ε hε => h3 ε hε θ) hε
      rwa [← mul_assoc, rho_mul_wj hjN] at h4
  -- conclusion
  obtain ⟨j, hj1, hj2, ht1, ht2, hw⟩ := exists_index ht0 hN
  have k1 := key j hj1 hj2 t ht1 ht2 htT 1 (Or.inl rfl) θ
  have k2 := key j hj1 hj2 t ht1 ht2 htT (-1) (Or.inr rfl) θ
  rw [← hw] at k1 k2
  have hκ : ((C.kj j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (C.kj_pos j).ne'
  set M := C.wf t * E t with hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans k1
  have eA : A ![t, x, y, θ] = (1 / 2 : ℂ) * (C.Rpm 1 j A H ![t, x, y, θ] + C.Rpm (-1) j A H ![t, x, y, θ]) := by
    simp only [Rpm_apply]; push_cast; ring
  have eH : H ![t, x, y, θ] = (((C.kj j : ℝ) : ℂ) / 2) *
      (C.Rpm 1 j A H ![t, x, y, θ] - C.Rpm (-1) j A H ![t, x, y, θ]) := by
    simp only [Rpm_apply]; push_cast; field_simp; ring
  constructor
  · rw [eA, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    calc _ ≤ 1 / 2 * (M + M) := by gcongr; exact (norm_add_le _ _).trans (add_le_add k1 k2)
      _ = M := by ring
  · rw [eH, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (C.kj_pos j)]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    calc _ ≤ C.kj j / 2 * (M + M) := by
          have := C.kj_pos j
          gcongr; exact (norm_sub_le _ _).trans (add_le_add k1 k2)
      _ = C.kj j * M := by ring
      _ ≤ 2 * C.L ^ 2 * M := by gcongr; exact C.kj_le j

end Config

/-! ### Lemma 6.1 in terms of the classes -/

section Classes

variable {k : ℕ} {a : ℤ}

/-- The interval of times `[τ₀, t_b)` of the first stage. -/
def J1 : Config k → Set ℝ := fun C => Ico (C.τ 0) C.tb

theorem J1_sub (C : Config k) : J1 C ⊆ C.Ia := fun _ ht =>
  ⟨lt_of_lt_of_le (by linarith [C.ta_lt_τ0, C.invL_pos]) ht.1, ht.2⟩

theorem ev_J1_sub : ∀ᶠ C in ev k, J1 C ⊆ C.Ia := Eventually.of_forall J1_sub

theorem J1_ge (C : Config k) : J1 C ⊆ Ici (C.τ 0) := fun _ ht => ht.1

theorem τ0_mem_J1 (C : Config k) : C.τ 0 ∈ J1 C := ⟨le_rfl, (C.τ_mem_Ia (Nat.zero_le _)).2⟩

theorem tB_mem_J1 (C : Config k) : C.tB ∈ J1 C := ⟨C.τ_mono (Nat.zero_le _) le_rfl, C.tB_mem_Ia.2⟩

/-- The integral of `𝗉` is at most `L`. -/
theorem ev_integral_pf : ∀ᶠ C in ev k, ∀ t ∈ J1 C, ∫ s in C.τ 0..t, C.pf s ≤ C.L := by
  filter_upwards [ev_N_le (k := k) 6 6] with C hC t ht
  have h1 := C.integral_pf_le ht.1
  have h2 := C.length_Ia (J1_sub C ht) (J1_sub C (τ0_mem_J1 C))
  rw [abs_of_nonneg (by linarith [ht.1])] at h2
  linarith

/-- **Lemma 6.1.** -/
theorem Sol.isO {A H SA SH : Fam k 4 ℂ} (h : ∀ C : Config k, C.Sol (A C) (H C) (SA C) (SH C))
    (hSA : IsO (fr4 J1 1) SA (Wt a wpw)) (hSH : IsO (fr4 J1 1) SH (Wt a wpw))
    (h0 : ∀ w : List (Fin 4), (∀ i ∈ w, i ≠ 0) → ∃ N : ℕ, ∀ᶠ C in ev k, ∀ x y θ : ℝ, |x| < 4 → |y| < 4 →
      ‖pdw w (A C) ![C.τ 0, x, y, θ]‖ ≤ C.L ^ N * (C.Λ ^ a * C.wj 1) ∧
        ‖pdw w (H C) ![C.τ 0, x, y, θ]‖ ≤ C.L ^ N * (C.Λ ^ a * C.wj 1)) :
    IsO (fr4 J1 1) A (Wt a ww) ∧ IsO (fr4 J1 1) H (Wt a ww) := by
  have key : ∀ m : ℕ, IsOn (fr4 J1 1) m A (Wt a ww) ∧ IsOn (fr4 J1 1) m H (Wt a ww) := by
    intro m
    -- the bounds without derivatives
    have hbd : ∀ {A H SA SH : Fam k 4 ℂ}, (∀ C : Config k, C.Sol (A C) (H C) (SA C) (SH C)) →
        IsO (fr4 J1 1) SA (Wt a wpw) → IsO (fr4 J1 1) SH (Wt a wpw) →
        (∃ N : ℕ, ∀ᶠ C in ev k, ∀ x y θ : ℝ, |x| < 4 → |y| < 4 →
          ‖A C ![C.τ 0, x, y, θ]‖ ≤ C.L ^ N * (C.Λ ^ a * C.wj 1) ∧
          ‖H C ![C.τ 0, x, y, θ]‖ ≤ C.L ^ N * (C.Λ ^ a * C.wj 1)) →
        Bd (fr4 J1 1) [] A (Wt a ww) ∧ Bd (fr4 J1 1) [] H (Wt a ww) := by
      intro A H SA SH h hSA hSH h0
      obtain ⟨N1, h1⟩ := hSA.bound
      obtain ⟨N2, h2⟩ := hSH.bound
      obtain ⟨N0, h0⟩ := h0
      set N := max N0 (max N1 N2) with hN
      have hb : ∀ᶠ C in ev k, ∀ p ∈ (fr4 J1 1).R C, ‖A C p‖ ≤ C.L ^ (N + 6) * Wt a ww C p ∧
          ‖H C p‖ ≤ C.L ^ (N + 6) * Wt a ww C p := by
        filter_upwards [h1, h2, h0, one_le_N (k := k), ev_integral_pf (k := k),
          ev_const_le_L 12] with C h1 h2 h0 hN1 hint hL p hp
        obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
        obtain ⟨ht, hx, hy⟩ := hp
        change |x| < 4 at hx
        change |y| < 4 at hy
        change t ∈ J1 C at ht
        have L0 := C.L_pos
        have hz := Λz_pos C a
        have hpow : ∀ n ≤ N, C.L ^ n ≤ C.L ^ N := fun n hn => pow_le_pow_right₀ C.one_le_L hn
        have hw1 := C.wj_pos 1
        have hh := (h C).propagation hN1 (x := x) (y := y) (B := C.L ^ N * C.Λ ^ a)
          (B₀ := C.L ^ N * C.Λ ^ a) (T := t) (fun s hs1 hs2 θ => ?_) (fun θ => ?_) ht.1 le_rfl θ
        · have hw := C.wf_pos t
          have hi := hint t ht
          have hi0 : 0 ≤ ∫ s in C.τ 0..t, C.pf s :=
            intervalIntegral.integral_nonneg ht.1 fun s _ => (C.pf_pos s).le
          have hLL : 1 + C.L ≤ 2 * C.L := by linarith
          have hb1 : C.wf t * (3 * C.L ^ 2 * (C.L ^ N * C.Λ ^ a + C.L ^ N * C.Λ ^ a *
              ∫ s in C.τ 0..t, C.pf s)) ≤ C.wf t * (6 * C.L ^ 3 * (C.L ^ N * C.Λ ^ a)) := by
            have : C.L ^ N * C.Λ ^ a + C.L ^ N * C.Λ ^ a * ∫ s in C.τ 0..t, C.pf s ≤
                (2 * C.L) * (C.L ^ N * C.Λ ^ a) := by
              calc _ = (1 + ∫ s in C.τ 0..t, C.pf s) * (C.L ^ N * C.Λ ^ a) := by ring
                _ ≤ _ := by gcongr; linarith
            calc _ ≤ C.wf t * (3 * C.L ^ 2 * ((2 * C.L) * (C.L ^ N * C.Λ ^ a))) := by gcongr
              _ = _ := by ring
          have hc : 12 * C.L ^ 5 ≤ C.L ^ 6 := by
            calc 12 * C.L ^ 5 ≤ C.L * C.L ^ 5 := by gcongr
              _ = C.L ^ 6 := by ring
          have hc' : 6 * C.L ^ 3 ≤ C.L ^ 6 := by
            have : C.L ^ 3 ≤ C.L ^ 5 := pow_le_pow_right₀ C.one_le_L (by norm_num)
            have h3 : 0 ≤ C.L ^ 5 := by positivity
            linarith
          have hWt : Wt a ww C ![t, x, y, θ] = C.Λ ^ a * C.wf t := rfl
          rw [hWt, pow_add]
          constructor
          · refine (hh.1.trans hb1).trans ?_
            calc _ = 6 * C.L ^ 3 * (C.L ^ N * (C.Λ ^ a * C.wf t)) := by ring
              _ ≤ C.L ^ 6 * (C.L ^ N * (C.Λ ^ a * C.wf t)) := by gcongr
              _ = _ := by ring
          · refine (hh.2.trans (mul_le_mul_of_nonneg_left hb1 (by positivity))).trans ?_
            calc _ = 12 * C.L ^ 5 * (C.L ^ N * (C.Λ ^ a * C.wf t)) := by ring
              _ ≤ C.L ^ 6 * (C.L ^ N * (C.Λ ^ a * C.wf t)) := by gcongr
              _ = _ := by ring
        · have hsm : (![s, x, y, θ] : Pt 4) ∈ (fr4 J1 1).R C := ⟨⟨hs1, hs2.trans_lt ht.2⟩, hx, hy⟩
          have hpw : 0 < C.pf s * C.wf s := mul_pos (C.pf_pos s) (C.wf_pos s)
          constructor
          · refine (h1 _ hsm).trans ?_
            change C.L ^ N1 * (C.Λ ^ a * (C.pf s * C.wf s)) ≤ _
            calc _ ≤ C.L ^ N * (C.Λ ^ a * (C.pf s * C.wf s)) := mul_le_mul_of_nonneg_right (hpow N1 (by omega)) (by positivity)
              _ = _ := by ring
          · refine (h2 _ hsm).trans ?_
            change C.L ^ N2 * (C.Λ ^ a * (C.pf s * C.wf s)) ≤ _
            calc _ ≤ C.L ^ N * (C.Λ ^ a * (C.pf s * C.wf s)) := mul_le_mul_of_nonneg_right (hpow N2 (by omega)) (by positivity)
              _ = _ := by ring
        · obtain ⟨a1, a2⟩ := h0 x y θ hx hy
          have : C.L ^ N0 * (C.Λ ^ a * C.wj 1) ≤ C.L ^ N * C.Λ ^ a * C.wj 1 := by
            calc _ ≤ C.L ^ N * (C.Λ ^ a * C.wj 1) := mul_le_mul_of_nonneg_right (hpow N0 (by omega)) (by positivity)
              _ = _ := by ring
          exact ⟨a1.trans this, a2.trans this⟩
      exact ⟨bd_nil_iff.2 ⟨N + 6, by filter_upwards [hb] with C hC p hp using (hC p hp).1⟩,
        bd_nil_iff.2 ⟨N + 6, by filter_upwards [hb] with C hC p hp using (hC p hp).2⟩⟩
    induction m generalizing A H SA SH with
    | zero =>
      obtain ⟨b1, b2⟩ := hbd h hSA hSH (h0 [] (by simp))
      exact ⟨isOn_zero b1, isOn_zero b2⟩
    | succ m ih =>
      obtain ⟨b1, b2⟩ := hbd h hSA hSH (h0 [] (by simp))
      have hz : ∀ i : Fin 4, i ≠ 0 → IsOn (fr4 J1 1) m (fun C => SF.pd i (A C)) (Wt a ww) ∧
          IsOn (fr4 J1 1) m (fun C => SF.pd i (H C)) (Wt a ww) := by
        intro i hi
        refine ih (fun C => (h C).dz hi) (hSA.pdz hi) (hSH.pdz hi) fun w hw => ?_
        obtain ⟨N, hN⟩ := h0 (w ++ [i]) (by
          intro j hj
          rw [List.mem_append, List.mem_singleton] at hj
          rcases hj with hj | rfl
          · exact hw j hj
          · exact hi)
        refine ⟨N, ?_⟩
        filter_upwards [hN] with C hC x y θ hx hy
        have := hC x y θ hx hy
        rwa [pdw_append, pdw_append, pdw_singleton, pdw_singleton] at this
      have hcost : ∀ i : Fin 4, i ≠ 0 → ∀ C : Config k, (fr4 (J1 (k := k)) 1).cost C i = 1 := by
        intro i hi C; fin_cases i <;> first | exact absurd rfl hi | rfl
      -- the derivatives in time
      have ht : ∀ {σ : Config k → SF ℝ ℝ} {G S : Fam k 4 ℂ},
          IsO (fr4 J1 1) (fun C => (lift 0 (σ C) : SF (Pt 4) ℝ)) (Wt 0 wp) →
          IsOn (fr4 J1 1) m G (Wt a ww) → IsO (fr4 J1 1) S (Wt a wpw) →
          IsOn (fr4 J1 1) m (fun C => rc (lift 0 (σ C)) * G C + S C)
            (fun C p => (fr4 J1 1).cost C 0 * Wt a ww C p) := by
        intro σ G S hσ hG hS
        have h1 : IsOn (fr4 J1 1) m (fun C => rc (lift 0 (σ C)) * G C) (Wt a wpw) :=
          (((hσ.ofReal (𝕜 := ℂ)).isOn m).mul hG).mono (.of_le (Eventually.of_forall fun C p _ =>
            le_of_eq (by simp only [Wt, wp, ww, wpw, zpow_zero]; ring)))
        refine (h1.add (hS.isOn m)).mono ((wle_wpw_ww a).trans (.of_le (Eventually.of_forall
          fun C p _ => le_of_eq ?_)))
        rw [fr4_cost_zero, Wt, Wt, Λz_add, zpow_one, pow_one]; ring
      constructor
      · refine IsOn.succ b1 fun i => ?_
        by_cases hi : i = 0
        · subst hi
          exact (ht isO_sigM (hz 3 (by decide)).2 hSA).congr' fun C => (h C).eqA.symm
        · refine (hz i hi).1.mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq ?_))
          rw [hcost i hi, one_mul]
      · refine IsOn.succ b2 fun i => ?_
        by_cases hi : i = 0
        · subst hi
          exact (ht isO_sigP (hz 3 (by decide)).1 hSH).congr' fun C => (h C).eqH.symm
        · refine (hz i hi).2.mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq ?_))
          rw [hcost i hi, one_mul]
  exact ⟨isO_iff_forall_isOn.2 fun m => (key m).1, isO_iff_forall_isOn.2 fun m => (key m).2⟩

end Classes

end MHD
