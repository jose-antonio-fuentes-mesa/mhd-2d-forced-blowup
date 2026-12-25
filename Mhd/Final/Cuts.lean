/-
Section 9.1 of the paper: the cut-offs in time `η_b, η_w, η_f` and the amplitude `ϱ`.
-/
import Mhd.Final.PullClass

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-- `Λ^n`, for large numerals `n`. -/
@[irreducible] def pw (n : ℕ) : ℝ := C.Λ ^ n
theorem pw_eq (n : ℕ) : C.pw n = C.Λ ^ n := by unfold pw; rfl
theorem pw_pos (n : ℕ) : 0 < C.pw n := by rw [pw_eq]; exact pow_pos C.Λ_pos n
theorem one_le_pw (n : ℕ) : 1 ≤ C.pw n := by rw [pw_eq]; exact one_le_pow₀ C.one_le_Λ
theorem pw_add (m n : ℕ) : C.pw (m + n) = C.pw m * C.pw n := by rw [pw_eq, pw_eq, pw_eq, pow_add]
theorem pw_le {m n : ℕ} (h : m ≤ n) : C.pw m ≤ C.pw n := by
  rw [pw_eq, pw_eq]; exact pow_le_pow_right₀ C.one_le_Λ h
theorem pw_z (n : ℕ) : C.pw n = C.Λ ^ (n : ℤ) := by rw [pw_eq, zpow_natCast]
theorem pw_inv_z (n : ℕ) : (C.pw n)⁻¹ = C.Λ ^ (-(n : ℤ)) := by rw [pw_eq, C.inv_pow_eq]

/-- The growth rate `hΓ` of the waves. -/
def gr : ℝ := C.hr * C.Γ
theorem gr_pos : 0 < C.gr := mul_pos C.hr_pos C.Γ_pos
theorem gr_eq : C.gr = C.k0 * C.pw 184 := by rw [pw_eq]; exact hrΓ_eq C
theorem del_pw : C.del = (C.pw 180)⁻¹ := by rw [pw_eq]; exact C.del_eq'

/-- The amplitude `ϱ(t) = e^{hΓ(t - t_f)}`. -/
def rhoT : SF ℝ ℝ := ⟨fun t => Real.exp (C.gr * (t - C.tf)), by fun_prop⟩

theorem rhoT_apply (t : ℝ) : C.rhoT t = Real.exp (C.gr * (t - C.tf)) := rfl
theorem rhoT_pos (t : ℝ) : 0 < C.rhoT t := Real.exp_pos _
theorem rhoT_le {t : ℝ} (h : t ≤ C.tf) : C.rhoT t ≤ 1 := by
  rw [rhoT_apply, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos C.gr_pos.le (by linarith)

theorem d1_rhoT : d1 C.rhoT = const C.gr * C.rhoT := by
  ext t
  rw [d1_apply]
  have h1 : HasDerivAt (fun t : ℝ => C.gr * (t - C.tf)) C.gr t := by
    simpa using ((hasDerivAt_id' t).sub_const C.tf).const_mul C.gr
  refine h1.exp.deriv.trans ?_
  change _ = C.gr * Real.exp _
  ring

theorem itd_rhoT (n : ℕ) : itd n C.rhoT = const (C.gr ^ n) * C.rhoT := by
  induction n with
  | zero => rw [pow_zero, map_one, one_mul]; rfl
  | succ n ih => rw [itd_succ, ih, d1_const_mul, d1_rhoT, ← mul_assoc, ← map_mul, pow_succ]

/-- The cut-off `η_w`, which switches on the waves. -/
def etw : SF ℝ ℝ := stA (C.pw 182) C.tB (-1)
/-- The cut-off `η_b`, which switches on the layer. -/
def etb : SF ℝ ℝ := stA C.Λ (C.τ 0 + 1 / (2 * C.L)) 0
/-- The cut-off `η_f`, which switches off the layer. -/
def etf : SF ℝ ℝ := 1 - stA (4 * C.gr) C.tf 2

/-- The amplitude `η_w ϱ` of the waves. -/
def wT : SF ℝ ℝ := C.etw * C.rhoT
/-- The amplitude `η_w ϱ` of the waves, as a profile. -/
def wP : Prof := rc (lift 0 C.wT)
/-- The function `η_w' ϱ`. -/
def wD : SF ℝ ℝ := d1 C.etw * C.rhoT

theorem etw_zero {t : ℝ} (h : t ≤ C.tB + (C.pw 182)⁻¹) : C.etw t = 0 := by
  have h1 := C.pw_pos 182
  rw [etw, stA_apply, stF_zero]
  generalize C.pw 182 = y at h h1 ⊢
  have h2 : y * (t - C.tB) ≤ y * y⁻¹ := by gcongr; linarith
  rw [mul_inv_cancel₀ h1.ne'] at h2
  linarith

theorem etw_one {t : ℝ} (h : C.tB + 2 * (C.pw 182)⁻¹ ≤ t) : C.etw t = 1 := by
  have h1 := C.pw_pos 182
  rw [etw, stA_apply, stF_one]
  generalize C.pw 182 = y at h h1 ⊢
  have h2 : y * (2 * y⁻¹) ≤ y * (t - C.tB) := by gcongr; linarith
  have h3 : y * (2 * y⁻¹) = 2 := by field_simp
  linarith

theorem etw_mem (t : ℝ) : 0 ≤ C.etw t ∧ C.etw t ≤ 1 := ⟨stF_nonneg _, stF_le_one _⟩

theorem etb_zero {t : ℝ} (h : t ≤ C.τ 0 + 1 / (2 * C.L)) : C.etb t = 0 := by
  rw [etb, stA_apply, stF_zero]
  have := C.Λ_pos
  nlinarith

theorem etb_one {t : ℝ} (h : C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹ ≤ t) : C.etb t = 1 := by
  have h1 := C.Λ_pos
  rw [etb, stA_apply, stF_one]
  have h2 : C.Λ * C.Λ⁻¹ ≤ C.Λ * (t - (C.τ 0 + 1 / (2 * C.L))) := by gcongr; linarith
  rw [mul_inv_cancel₀ h1.ne'] at h2
  linarith

theorem etf_apply (t : ℝ) : C.etf t = 1 - stF (4 * C.gr * (t - C.tf) + 2) := rfl

theorem etf_one {t : ℝ} (h : t ≤ C.tf - 1 / (2 * C.gr)) : C.etf t = 1 := by
  have h1 := C.gr_pos
  rw [etf_apply, stF_zero, sub_zero]
  have h2 : 4 * C.gr * (t - C.tf) ≤ 4 * C.gr * (-(1 / (2 * C.gr))) := by gcongr; linarith
  have h3 : 4 * C.gr * (-(1 / (2 * C.gr))) = -2 := by field_simp; norm_num
  linarith

theorem etf_zero {t : ℝ} (h : C.tf - 1 / (4 * C.gr) ≤ t) : C.etf t = 0 := by
  have h1 := C.gr_pos
  rw [etf_apply, stF_one, sub_self]
  have h2 : 4 * C.gr * (-(1 / (4 * C.gr))) ≤ 4 * C.gr * (t - C.tf) := by gcongr; linarith
  have h3 : 4 * C.gr * (-(1 / (4 * C.gr))) = -1 := by field_simp
  linarith

theorem etf_mem (t : ℝ) : 0 ≤ C.etf t ∧ C.etf t ≤ 1 := by
  rw [etf_apply]
  constructor
  · linarith [stF_le_one (4 * C.gr * (t - C.tf) + 2)]
  · linarith [stF_nonneg (4 * C.gr * (t - C.tf) + 2)]

/-- Functions of time are constants for `d_a`. -/
theorem dd_time (c : Fin 2) (f : SF ℝ ℝ) : C.dd c (rc (lift 0 f)) = 0 := by
  have h : ∀ i : Fin 4, i ≠ 0 → pd i (rc (lift 0 f)) = 0 := fun i hi => by
    rw [pd_ofReal, pd_lift_ne (Ne.symm hi)]; exact map_zero _
  rw [dd_eq, h 3 (by decide), h _ (zi_ne_zero c)]; ring

theorem tr_time (f : SF ℝ ℝ) : C.tr (rc (lift 0 f)) = rc (lift 0 (d1 f)) := by
  have h : ∀ i : Fin 4, i ≠ 0 → pd i (rc (lift 0 f)) = 0 := fun i hi => by
    rw [pd_ofReal, pd_lift_ne (Ne.symm hi)]; exact map_zero _
  rw [tr_eq, h 1 (by decide), h 2 (by decide), h 3 (by decide), pd_ofReal, pd_lift_self]; ring

theorem dd_wP (c : Fin 2) : C.dd c C.wP = 0 := C.dd_time c _

/-- The equation for the amplitude of the waves. -/
theorem tr_wP : C.tr C.wP = const ((C.hr * C.Γ : ℝ) : ℂ) * C.wP + rc (lift 0 C.wD) := by
  have h : d1 C.wT = const C.gr * C.wT + C.wD := by
    have h2 : d1 C.rhoT = const C.gr * C.rhoT := C.d1_rhoT
    rw [d1] at h2
    have h3 : d1 (C.etw * C.rhoT) = C.etw * d1 C.rhoT + C.rhoT * d1 C.etw := D_mul _ _ _
    rw [wT, wD, h3]
    change C.etw * D 1 C.rhoT + _ = _
    rw [h2]; ring
  rw [wP, tr_time, h, map_add, map_mul, rc_add, rc_mul]; rfl

theorem conj_wP : SF.conj C.wP = C.wP := conj_ofReal _
theorem rfl4_wP : rfl4 C.wP = C.wP := rfl

/-- The cut-off of the waves vanishes before `t_B + Λ^{-182}`. -/
theorem wP_zero {p : Pt 4} (h : p 0 < C.tB + (C.pw 182)⁻¹) : ⇑C.wP =ᶠ[𝓝 p] ⇑(0 : Prof) := by
  have ho : IsOpen {q : Pt 4 | q 0 < C.tB + (C.pw 182)⁻¹} := isOpen_lt (continuous_apply 0) continuous_const
  filter_upwards [ho.mem_nhds h] with q hq
  change ((C.etw (q 0) * C.rhoT (q 0) : ℝ) : ℂ) = 0
  rw [C.etw_zero (le_of_lt hq)]; simp

end Config

/-! ### Times -/

theorem ev_L_pow (a : ℝ) (n : ℕ) : ∀ᶠ C : Config k in ev k, a * C.L ^ n ≤ C.Λ := by
  filter_upwards [ev_const_le_L (k := k) a, ev_L_pow_le_Λ (k := k) (n + 1)] with C h1 h2
  have := C.L_pos
  calc a * C.L ^ n ≤ C.L * C.L ^ n := by gcongr
    _ = C.L ^ (n + 1) := by ring
    _ ≤ _ := h2

theorem ev_const_le_Λ (a : ℝ) : ∀ᶠ C : Config k in ev k, a ≤ C.Λ := by
  filter_upwards [ev_L_pow (k := k) a 0] with C h
  simpa using h

/-- The times of the end of the second stage. -/
theorem ev_gr : ∀ᶠ C : Config k in ev k, 4 / C.gr ≤ C.del ∧ 1 / C.gr ≤ C.L⁻¹ ∧
    2 * (C.pw 182)⁻¹ ≤ C.del / 2 := by
  filter_upwards [ev_const_le_Λ (k := k) (4 * kmin⁻¹), ev_const_le_Λ (k := k) 4, ev_L_pow_le_Λ (k := k) 1]
    with C h1 h2 h3
  have hkm := kmin_pos
  have hk := (k0_mem C).1
  have hk0 := C.k0_pos
  have hΛ := C.Λ_pos
  have hΛ1 := C.one_le_Λ
  have h180 := C.pw_pos 180
  have h180' := C.one_le_pw 180
  have e4 : C.pw 184 = C.pw 180 * C.Λ ^ 4 := by rw [C.pw_add 180 4, C.pw_eq 4]
  have e2 : C.pw 182 = C.pw 180 * C.Λ ^ 2 := by rw [C.pw_add 180 2, C.pw_eq 2]
  have hΛ4 : 4 * kmin⁻¹ ≤ C.Λ ^ 4 := h1.trans (le_self_pow₀ hΛ1 (by norm_num))
  have hL := C.L_pos
  rw [C.gr_eq, C.del_pw, e2, e4]
  generalize C.pw 180 = y at h180 h180' ⊢
  have a1 : 4 / (C.k0 * (y * C.Λ ^ 4)) ≤ y⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 ≤ C.k0 * C.Λ ^ 4 := by
      calc (4 : ℝ) = kmin * (4 * kmin⁻¹) := by field_simp
        _ ≤ C.k0 * C.Λ ^ 4 := by gcongr
    calc (4 : ℝ) ≤ C.k0 * C.Λ ^ 4 := this
      _ = y⁻¹ * (C.k0 * (y * C.Λ ^ 4)) := by field_simp
  refine ⟨a1, ?_, ?_⟩
  · have a2 : 1 / (C.k0 * (y * C.Λ ^ 4)) ≤ C.Λ⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ C.k0 * C.Λ ^ 3 := by
        have h5 : 4 * kmin⁻¹ ≤ C.Λ ^ 3 := h1.trans (le_self_pow₀ hΛ1 (by norm_num))
        calc (1 : ℝ) ≤ 4 := by norm_num
          _ = kmin * (4 * kmin⁻¹) := by field_simp
          _ ≤ C.k0 * C.Λ ^ 3 := by gcongr
      calc (1 : ℝ) ≤ (C.k0 * C.Λ ^ 3) * y := by nlinarith
        _ = C.Λ⁻¹ * (C.k0 * (y * C.Λ ^ 4)) := by field_simp
    refine a2.trans (inv_anti₀ hL ?_)
    rwa [pow_one] at h3
  · rw [mul_inv]
    have a3 : (C.Λ ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      refine inv_anti₀ (by norm_num) ?_
      nlinarith
    have hy := inv_pos.2 h180
    calc 2 * (y⁻¹ * (C.Λ ^ 2)⁻¹) ≤ 2 * (y⁻¹ * (1 / 4)) := by gcongr
      _ = _ := by ring

/-! ### Classes -/

theorem abs_itd_stA {B : ℕ → ℝ} (hB : ∀ n x, |itd n stF x| ≤ B n) {a : ℝ} (ha : 0 ≤ a) (τ b : ℝ) (n : ℕ) (t : ℝ) :
    |itd n (stA a τ b) t| ≤ B n * a ^ n := by
  rw [itd_stA]
  change |a ^ n * itd n stF _| ≤ _
  rw [abs_mul, abs_pow, abs_of_nonneg ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB n _) (pow_nonneg ha n)

theorem ev_gr_le : ∀ᶠ C : Config k in ev k, 4 * C.gr ≤ C.pw 185 := by
  filter_upwards [ev_const_le_Λ (k := k) (4 * kmax)] with C h
  have hk := (k0_mem C).2
  have h1 := C.pw_pos 184
  have e : C.pw 185 = C.Λ * C.pw 184 := by rw [C.pw_add 184 1, C.pw_eq 1, pow_one, mul_comm]
  rw [C.gr_eq, e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((by linarith : 4 * C.k0 ≤ 4 * kmax).trans h) h1.le

/-- Functions of time, with derivatives that cost `Λ^{185}`. -/
theorem isO_time185 {J : Config k → Set ℝ} {a : ℤ} {f : Config k → SF ℝ ℝ} (hf : ∀ l : ℕ, ∃ N : ℕ, ∀ᶠ C in ev k,
    ∀ t ∈ J C, |itd l (f C) t| ≤ C.pw 185 ^ l * C.L ^ N * C.Λ ^ a) :
    IsO (fr3 J 185) (fun C => (lift 0 (f C) : SF3 ℝ)) (Wt a one1) := by
  refine isO_time3 fun l => ?_
  obtain ⟨N, hN⟩ := hf l
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC t ht
  rw [pow_mul, ← C.pw_eq]; exact hC t ht

/-- The amplitude `ϱ` is `O(1)`, with derivatives that cost `Λ^{185}`. -/
theorem isO_rhoT {J : Config k → Set ℝ} (hJ : ∀ C, ∀ t ∈ J C, t ≤ C.tf) :
    IsO (fr3 J 185) (fun C => (lift 0 C.rhoT : SF3 ℝ)) (Wt 0 one1) := by
  refine isO_time185 fun l => ⟨0, ?_⟩
  filter_upwards [ev_gr_le (k := k)] with C h t ht
  rw [C.itd_rhoT, pow_zero, zpow_zero, mul_one, mul_one]
  change |C.gr ^ l * C.rhoT t| ≤ _
  rw [abs_mul, abs_of_pos (C.rhoT_pos t), abs_pow, abs_of_pos C.gr_pos]
  have h1 := C.gr_pos
  have h2 := C.rhoT_le (hJ C t ht)
  have h3 := C.rhoT_pos t
  have h4 : C.gr ≤ C.pw 185 := by linarith
  have h5 := (pow_pos (C.pw_pos 185) l).le
  calc _ ≤ C.pw 185 ^ l * 1 := by gcongr
    _ = _ := mul_one _

/-- A transition function is `O(1)`. -/
theorem isO_stA {J : Config k → Set ℝ} {a τ : Config k → ℝ} (ha : ∀ᶠ C in ev k, 0 ≤ a C ∧ a C ≤ C.pw 185) (b : ℝ) :
    IsO (fr3 J 185) (fun C => (lift 0 (stA (a C) (τ C) b) : SF3 ℝ)) (Wt 0 one1) := by
  choose B hB0 hB using exists_bound_stF
  refine isO_time185 fun l => ⟨1, ?_⟩
  filter_upwards [ev_const_le_L (k := k) (B l), ha] with C h h' t _
  rw [zpow_zero, mul_one, pow_one]
  refine (abs_itd_stA hB h'.1 (τ C) b l t).trans ?_
  have h2 := pow_le_pow_left₀ h'.1 h'.2 l
  have := pow_nonneg h'.1 l
  have := C.L_pos
  calc B l * a C ^ l ≤ C.L * C.pw 185 ^ l := by gcongr
    _ = _ := mul_comm _ _

/-- The amplitude `η_w ϱ` is `O(1)`. -/
theorem isO_wT {J : Config k → Set ℝ} (hJ : ∀ C, ∀ t ∈ J C, t ≤ C.tf) :
    IsO (fr3 J 185) (fun C => (lift 0 C.wT : SF3 ℝ)) (Wt 0 one1) :=
  ((isO_stA (J := J) (a := fun C => C.pw 182) (τ := fun C => C.tB) (Eventually.of_forall fun C =>
    ⟨(C.pw_pos 182).le, C.pw_le (by norm_num)⟩) (-1)).coef_mul (isO_rhoT hJ)
    (by norm_num)).congr' fun C => by rw [Config.wT, map_mul]; rfl

/-- Where `η_w' ≠ 0` the amplitude `ϱ` is smaller than any power of `Λ`. -/
theorem ev_rho_small (m : ℕ) : ∀ᶠ C : Config k in ev k, ∀ t, t ≤ C.tB + 2 * (C.pw 182)⁻¹ → C.rhoT t ≤ (C.Λ ^ m)⁻¹ := by
  have hc : 0 < kmin / 2 := half_pos kmin_pos
  filter_upwards [ev_exp_le (k := k) hc m, ev_gr (k := k), ev_L_pow_le_Λ (k := k) 1] with C h1 h2 h3 t ht
  refine le_trans ?_ h1
  rw [C.rhoT_apply]
  refine Real.exp_le_exp.2 ?_
  have hd := C.del_pos
  have h4 : t - C.tf ≤ -(C.del / 2) := by rw [Config.tf]; linarith [h2.2.2]
  have h5 : C.gr * (t - C.tf) ≤ C.gr * -(C.del / 2) := mul_le_mul_of_nonneg_left h4 C.gr_pos.le
  have h6 : kmin * C.L ≤ C.gr * C.del := by
    have e4 : C.pw 184 = C.pw 180 * C.Λ ^ 4 := by rw [C.pw_add 180 4, C.pw_eq 4]
    have h180 := C.pw_pos 180
    rw [C.gr_eq, C.del_pw, e4]
    generalize C.pw 180 = y at h180 ⊢
    have e5 : C.k0 * (y * C.Λ ^ 4) * y⁻¹ = C.k0 * C.Λ ^ 4 := by field_simp
    rw [e5]
    rw [pow_one] at h3
    have := (k0_mem C).1
    have := kmin_pos
    have := C.L_pos
    have h7 : C.L ≤ C.Λ ^ 4 := h3.trans (le_self_pow₀ C.one_le_Λ (by norm_num))
    have := C.k0_pos.le
    gcongr
  linarith

/-- The function `η_w' ϱ` is smaller than any power of `Λ`. -/
theorem isO_wD {J : Config k → Set ℝ} (d : ℤ) :
    IsO (fr3 J 185) (fun C => (lift 0 C.wD : SF3 ℝ)) (Wt d one1) := by
  choose B hB0 hB using exists_bound_stF
  refine isO_time185 fun l => ⟨1, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -d + 182 ≤ m := ⟨(-d + 182).toNat, Int.self_le_toNat _⟩
  set M := ∑ i ∈ Finset.range (l + 1), B (i + 1) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hB0 _
  filter_upwards [ev_const_le_L (k := k) (2 ^ l * M), ev_gr_le (k := k), ev_rho_small (k := k) m] with C h1 h2 h3 t _
  have hg := C.gr_pos
  have hz := Λz_pos C d
  have hL := C.L_pos
  have h182 := C.pw_pos 182
  have h185 := C.pw_pos 185
  have hle : C.pw 182 ≤ C.pw 185 := C.pw_le (by norm_num)
  have hg' : C.gr ≤ C.pw 185 := by linarith
  rw [pow_one]
  by_cases hw : t ≤ C.tB + 2 * (C.pw 182)⁻¹
  · have f1 : ∀ a ≤ l, ‖itd a (d1 C.etw) t‖ ≤ (M * C.pw 182) * C.pw 185 ^ a := by
      intro a ha
      rw [← itd_succ']
      have h4 := abs_itd_stA hB h182.le C.tB (-1) (a + 1) t
      refine h4.trans ?_
      have h5 : B (a + 1) ≤ M := Finset.single_le_sum (f := fun i => B (i + 1)) (fun i _ => hB0 _)
        (Finset.mem_range.2 (by omega))
      calc B (a + 1) * C.pw 182 ^ (a + 1) = B (a + 1) * C.pw 182 * C.pw 182 ^ a := by ring
        _ ≤ _ := by gcongr
    have f2 : ∀ b ≤ l, ‖itd b C.rhoT t‖ ≤ (C.Λ ^ m)⁻¹ * C.pw 185 ^ b := by
      intro b _
      rw [C.itd_rhoT]
      change ‖C.gr ^ b * C.rhoT t‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (C.rhoT_pos t), abs_pow, abs_of_pos hg, mul_comm]
      have := h3 t hw
      have := C.rhoT_pos t
      have := (inv_pos.2 (pow_pos C.Λ_pos m)).le
      gcongr
    have h6 := norm_itd_mul_le (n := l) (mul_nonneg hM0 h182.le) h185.le f1 f2
    refine h6.trans ?_
    have e1 : C.pw 182 * (C.Λ ^ m)⁻¹ ≤ C.Λ ^ d := by
      rw [C.inv_pow_eq, C.pw_z, ← Λz_add]
      exact Λz_le C (by push_cast; linarith)
    have hp : 0 < C.pw 185 ^ l := pow_pos h185 l
    have hq : 0 ≤ C.pw 182 * (C.Λ ^ m)⁻¹ := mul_nonneg h182.le (inv_pos.2 (pow_pos C.Λ_pos m)).le
    calc 2 ^ l * (M * C.pw 182) * (C.Λ ^ m)⁻¹ * C.pw 185 ^ l
        = (2 ^ l * M) * (C.pw 182 * (C.Λ ^ m)⁻¹) * C.pw 185 ^ l := by ring
      _ ≤ C.L * C.Λ ^ d * C.pw 185 ^ l := by gcongr
      _ = _ := by ring
  · -- after the transition `η_w` is constant
    have e : ⇑C.wD =ᶠ[𝓝 t] ⇑(const 0 : SF ℝ ℝ) := by
      filter_upwards [Ioi_mem_nhds (not_le.1 hw)] with u hu
      have e1 : ⇑C.etw =ᶠ[𝓝 u] ⇑(const 1 : SF ℝ ℝ) := by
        filter_upwards [Ioi_mem_nhds hu] with v hv using C.etw_one (le_of_lt hv)
      have e2 := (D_congr_of_eventuallyEq e1 (1 : ℝ)).eq_of_nhds
      rw [D_const] at e2
      change d1 C.etw u * C.rhoT u = 0
      have e3 : d1 C.etw u = 0 := e2
      rw [e3, zero_mul]
    rw [(itd_congr e l).eq_of_nhds, itd_zero', abs_zero]
    positivity

/-- The cut-off `η_f` is `O(1)` for all times. -/
theorem isO_etf {J : Config k → Set ℝ} : IsO (fr3 J 185) (fun C => (lift 0 C.etf : SF3 ℝ)) (Wt 0 one1) :=
  (isO_one.sub (isO_stA (J := J) (a := fun C => 4 * C.gr) (τ := fun C => C.tf) (by
    filter_upwards [ev_gr_le (k := k)] with C h
    exact ⟨by have := C.gr_pos; positivity, h⟩) 2)).congr' fun C => by rw [Config.etf, map_sub, map_one]

end MHD
