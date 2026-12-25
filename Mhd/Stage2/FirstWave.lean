/-
Section 8.4 of the paper: the first wave (8.15).
-/
import Mhd.Stage2.LinStep

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- The cut-off `χ_w`. -/
def chw : Prof := rc (cutz (1 / 8) (1 / 4))

/-- The first wave, on the line: `-r χ_w ϖ`. -/
def zwl (C : Config k) : Prof := const ((-C.r : ℝ) : ℂ) * chw * lift 3 (vpi C.μ)
/-- Its stream function: `-r χ_w γ`. -/
def uwl (C : Config k) : Prof := const ((-C.r : ℝ) : ℂ) * chw * lift 3 (gam C.μ)

theorem supZ_chw : SupZ (1 / 4) chw := (supZ_cutz (by norm_num) (by norm_num)).ofReal

theorem pd_chw {i : Fin 4} (h1 : i ≠ 1) (h2 : i ≠ 2) : pd i chw = 0 := by
  have h : pd i (cutz (1 / 8) (1 / 4)) = 0 := by
    rw [cutz, pd_mul, pd_lift_ne (Ne.symm h1), pd_lift_ne (Ne.symm h2)]; simp
  rw [chw, pd_ofReal, h]; exact map_zero _

theorem isO_rc : IsO F2 (fun C : Config k => (const ((-C.r : ℝ) : ℂ) : Prof)) (Wt (-28) one1) := by
  refine isO_const_wt ⟨0, Eventually.of_forall fun C => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos C.r_pos, pow_zero, one_mul, C.r_eq]
  exact le_of_eq ((C.inv_pow_eq 28).trans
    (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num : (-((28 : ℕ) : ℤ)) = -28)))

theorem isO_chw : IsO F2 (fun _ : Config k => chw) (Wt 0 one1) :=
  (isO_cutz (J := J2) (s := 150) (1 / 8) (1 / 4)).ofReal

theorem isO_rchw : IsO F2 (fun C : Config k => const ((-C.r : ℝ) : ℂ) * chw) (Wt (-28) one1) :=
  isO_rc.coef_mul isO_chw (by norm_num)

theorem pd_rchw (C : Config k) {i : Fin 4} (h1 : i ≠ 1) (h2 : i ≠ 2) :
    pd i (const ((-C.r : ℝ) : ℂ) * chw) = 0 := by rw [pd_mul, pd_const, pd_chw h1 h2]; ring

/-- The equation for the first wave. -/
theorem first_line : LineOut 1 1 (-200) (-28) (fun _ : Config k => (0 : Prof)) (fun C => zwl C) (fun C => uwl C)
    (fun _ => 0) where
  supT C t x y θ h := by
    change _ * vpi C.μ θ = 0
    rw [vpi_zero (Or.inr (by linarith)), mul_zero]
  supZ C := (supZ_chw.mul_left _).mul_right _
  van := Eventually.of_forall fun C t x y θ _ h => by
    change _ * vpi C.μ θ = 0
    rw [vpi_zero (h.imp le_of_lt le_of_lt), mul_zero]
  cl := isO_vpi_mul isO_rchw
  inv := by
    refine negl_inv (al_ge (by norm_num)) (fun C t x y θ h => ?_) (Eventually.of_forall fun C => ?_) ?_
    · change _ * vpi C.μ θ = 0
      rw [vpi_zero (Or.inr (by linarith)), mul_zero]
    · have h3 := pd_rchw C (i := 3) (by decide) (by decide)
      have e : pd 3 (uwl C) = const ((-C.r : ℝ) : ℂ) * chw * lift 3 (d1 (gam C.μ)) := by
        rw [uwl, pd_mul, h3, pd_lift_self]; ring
      rw [e, pd_mul, h3, pd_lift_self, gam_ode, map_add, map_mul, al_one, uwl, zwl]
      have e2 : (lift 3 (const ((kap0 C.μ ^ 2 : ℝ) : ℂ) : SF ℝ ℂ) : Prof) = const ((kap0 C.μ ^ 2 : ℝ) : ℂ) := rfl
      rw [e2]; ring
    · refine (negl_gcut_gam.mul_right isO_rchw).congr' fun C => ?_
      have h3 := pd_rchw C (i := 3) (by decide) (by decide)
      have e : pd 3 (uwl C) = const ((-C.r : ℝ) : ℂ) * chw * lift 3 (d1 (gam C.μ)) := by
        rw [uwl, pd_mul, h3, pd_lift_self]; ring
      have e2 : (lift 3 (gcut (chcC C.L) (gam C.μ)) : Prof) = const 2 * lift 3 (d1 (chcC C.L)) *
          lift 3 (d1 (gam C.μ)) + lift 3 (d1 (d1 (chcC C.L))) * lift 3 (gam C.μ) := by
        rw [gcut, map_add, map_mul, map_mul, map_mul]; rfl
      rw [eps0, e, e2, uwl]; ring
  eq := Eventually.of_forall fun C t x y θ _ => by
    have h0 : pd 0 (zwl C) = 0 := by
      rw [zwl, pd_mul, pd_rchw C (by decide) (by decide), pd_lift_ne (i := (0 : Fin 4)) (j := 3) (by decide)]
      ring
    have h1 := vpi_eq C.μ θ
    have hik : C.ik ((1 : ℕ) : ℤ) = Complex.I * ((kap0 C.μ : ℝ) : ℂ) := by
      rw [Config.ik]; simp [Config.k0]
    have hjh : ((((1 : ℕ) : ℝ) * C.hr : ℝ) : ℂ) = ((C.μ * kap0 C.μ : ℝ) : ℂ) := by
      rw [Config.hr, Config.k0]; push_cast; ring
    rw [h0, hik, hjh]
    change _ * (0 : ℂ) + _ * (((-C.r : ℝ) : ℂ) * chw _ * vpi C.μ θ) - _ * (((-C.r : ℝ) : ℂ) * chw _ * gam C.μ θ) =
      (0 : ℂ) + 0
    linear_combination (((-C.r : ℝ) : ℂ) * chw ![t, x, y, θ]) * h1
  supT₁ _ := SupT.zero
  supZ₁ _ := SupZ.zero
  van₁ := Eventually.of_forall fun _ => VanK.zero
  cl₁ := isO_zero_wt one1_nonneg

/-- The first wave, extended by periodicity. -/
def zw (C : Config k) : Prof := per C.P (zwl C)

/-- The indices of the first wave. -/
def Iw : Finset (ℕ × ℤ) := {(1, 1), (1, -1)}

theorem mem_Iw {i : ℕ × ℤ} : i ∈ Iw ↔ i = (1, 1) ∨ i = (1, -1) := by simp [Iw]

/-- **The first wave** (8.15). -/
def ZW (C : Config k) : Fm := build Iw fun i => if 0 < i.2 then zw C else SF.conj (zw C)

theorem co_ZW (C : Config k) (i : ℕ × ℤ) :
    (ZW C).co i = if i = (1, 1) then zw C else if i = (1, -1) then SF.conj (zw C) else 0 := by
  rw [ZW, co_build]
  by_cases h1 : i = (1, 1)
  · rw [ite_eq_left (mem_Iw.2 (Or.inl h1)), ite_eq_left h1, h1, ite_eq_left (by decide)]
  · by_cases h2 : i = (1, -1)
    · rw [ite_eq_left (mem_Iw.2 (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, h2, ite_eq_right (by decide)]
    · rw [ite_eq_right (fun h => (mem_Iw.1 h).elim h1 h2), ite_eq_right h1, ite_eq_right h2]

theorem wave_zw : WaveF (-28) (fun C : Config k => zw C) :=
  ⟨fun C => zwl C, first_line.supT, first_line.supZ, first_line.cl, first_line.van, fun _ => rfl⟩

theorem wave_ZW (i : ℕ × ℤ) : WaveF (-28) (fun C : Config k => (ZW C).co i) := by
  by_cases h1 : i = (1, 1)
  · exact wave_zw.congr' fun C => by rw [co_ZW, ite_eq_left h1]
  · by_cases h2 : i = (1, -1)
    · exact wave_zw.conj.congr' fun C => by rw [co_ZW, ite_eq_right h1, ite_eq_left h2]
    · exact WaveF.zero.congr' fun C => by rw [co_ZW, ite_eq_right h1, ite_eq_right h2]

theorem ZW_zero (C : Config k) {i : ℕ × ℤ} (h : i ∉ Iw) : (ZW C).co i = 0 := by
  rw [ZW, co_build, ite_eq_right h]

theorem Iw_ne {i : ℕ × ℤ} (h : i ∈ Iw) : i.2 ≠ 0 ∧ i.1 = 1 := by
  rcases mem_Iw.1 h with rfl | rfl <;> exact ⟨by decide, rfl⟩

theorem ZW_zero' (C : Config k) {i : ℕ × ℤ} (h : i.2 = 0) : (ZW C).co i = 0 := ZW_zero C fun hi => (Iw_ne hi).1 h

/-- The first wave is in the class `𝖷(-60)`. -/
theorem wx_ZW {ex : ℕ × ℤ → ℤ} (he : ∀ i ∈ Iw, -28 ≤ ex i) : WX Iw ex (fun _ : Config k => 0) (fun C => ZW C) where
  supA _ _ _ := rfl
  supZ C i hi := ZW_zero C hi
  perA _ _ := PerT.zero
  perZ C i := (wave_ZW i).perT C
  zA _ _ := SupZ.zero
  zZ C i := ((wave_ZW i).supZ C).mono (by norm_num)
  clA _ := isO_zero_wt one1_nonneg
  clZ i := by
    by_cases hi : i ∈ Iw
    · exact (wave_ZW i).isO.up (he i hi)
    · exact (isO_zero_wt one1_nonneg).congr' fun C => (ZW_zero C hi).symm
  clM i h0 := (isO_zero_wt one1_nonneg).congr' fun C => by
    rw [ZW_zero' C h0, Config.nav, Config.av_zero, mul_zero]
  wA _ _ _ := rfl
  wZ i _ := by
    by_cases hi : i ∈ Iw
    · exact (wave_ZW i).up (he i hi)
    · exact WaveF.zero.congr' fun C => (ZW_zero C hi).symm
  vA := Eventually.of_forall fun _ _ => VanC.zero
  vZ := by
    have hfin : ∀ᶠ C : Config k in ev k, ∀ i ∈ Iw, VanK C ((ZW C).co i) := by
      rw [Finset.eventually_all]; intro i _; exact (wave_ZW i).vanK
    filter_upwards [hfin] with C hC i c
    by_cases hi : i ∈ Iw
    · exact (hC i hi).dl _ _
    · rw [ZW_zero C hi, Config.dl_zero_fn]; exact VanK.zero
  vN := by
    have hfin : ∀ᶠ C : Config k in ev k, ∀ i ∈ Iw, VanK C ((ZW C).co i) := by
      rw [Finset.eventually_all]; intro i _; exact (wave_ZW i).vanK
    filter_upwards [hfin] with C hC i _
    by_cases hi : i ∈ Iw
    · exact hC i hi
    · rw [ZW_zero C hi]; exact VanK.zero

theorem rfl4_lift3 (f : SF ℝ ℂ) : rfl4 (lift 3 f) = lift 3 (rfR f) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [rfl4_vec]; rfl

theorem conj_lift3 (f : SF ℝ ℂ) : SF.conj (lift 3 f : Prof) = lift 3 (SF.conj f) := rfl

/-- The symmetry of the first wave. -/
theorem sym_zw : ∀ᶠ C : Config k in ev k, rfl4 (zw C) = SF.conj (zw C) := by
  obtain ⟨c₂, _, hm⟩ := ev_mode (k := k)
  filter_upwards [hm] with C hC
  have h1 : cr (gam C.μ) = gam C.μ := hC.2.2.1
  have h2 : cr (vpi C.μ) = vpi C.μ := by
    have h3 : cr (Vp C.μ) = Vp C.μ := by
      ext θ
      rw [cr_apply, Vp_neg_theta, Complex.conj_conj]
    have h4 : cr (Vp C.μ * gam C.μ) = cr (Vp C.μ) * cr (gam C.μ) := by simp only [cr, map_mul]
    have h5 : cr (-(Vp C.μ * gam C.μ)) = -cr (Vp C.μ * gam C.μ) := by simp only [cr, map_neg]
    rw [vpi, h5, h4, h3, h1]
  have h6 : rfR (vpi C.μ) = SF.conj (vpi C.μ) := by
    have := congrArg SF.conj h2
    rw [← this]
    ext θ
    change rfR (vpi C.μ) θ = (starRingEnd ℂ) ((starRingEnd ℂ) (rfR (vpi C.μ) θ))
    rw [Complex.conj_conj]
  have h7 : rfl4 (const ((-C.r : ℝ) : ℂ) : Prof) = const ((-C.r : ℝ) : ℂ) := rfl
  have h8 : rfl4 chw = chw := by rw [chw, rfl4_ofReal, rfl4_cutz]
  have h9 : SF.conj chw = chw := conj_ofReal _
  rw [zw, ← per_rfl4 (first_line.supT C), ← per_conj (perOK5 C (first_line.supT C))]
  congr 1
  rw [zwl, map_mul, map_mul, h7, h8, rfl4_lift3, h6, map_mul, map_mul, conj_constR, h9, conj_lift3]

theorem sym_ZW : ∀ᶠ C : Config k in ev k, SymF 0 (ZW C) := by
  filter_upwards [sym_zw (k := k)] with C hC
  have hC' : rfl4 (SF.conj (zw C)) = zw C := by rw [← hC, rfl4_rfl4]
  have b1 : barH (1, 1) = (1, -1) := rfl
  have b2 : barH (1, -1) = (1, 1) := by rw [barH_apply]; simp
  have key : ∀ (φ : Prof →+* Prof), φ (zw C) = SF.conj (zw C) → φ (SF.conj (zw C)) = zw C →
      ∀ i, φ ((ZW C).co i) = (ZW C).co (barH i) := by
    intro φ e1 e2 i
    by_cases h1 : i = (1, 1)
    · rw [h1, b1, co_ZW, co_ZW, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, e1]
    · by_cases h2 : i = (1, -1)
      · rw [h2, b2, co_ZW, co_ZW, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, e2]
      · have h3 : barH i ∉ Iw := fun h => by
          rcases mem_Iw.1 h with h | h
          · exact h2 (by rw [← barH_barH i, h, b1])
          · exact h1 (by rw [← barH_barH i, h, b2])
        rw [ZW_zero C h3, ZW_zero C (fun h => (mem_Iw.1 h).elim h1 h2), map_zero]
  refine SymF.mk_co (fun i => ?_) (key _ rfl (conj_conj' _)) (fun i => ?_) (key _ hC hC')
  · rw [Fm.co_zero, Fm.co_zero, map_zero]
  · rw [Fm.co_zero, Fm.co_zero, map_zero, neg_zero]

/-- The linear terms of the first wave. -/
theorem ring_ZW {n : ℕ} {A0 A Z : Fam k 4 ℂ} (hS : Stage1 n A0 A Z) (i : ℕ × ℤ) :
    RingF 23 (fun C => C.LZl (Z C) i ((ZW C).co i)) := by
  have h1 : RingF 23 (fun C => C.LZl (Z C) (1, 1) (zw C)) := by
    refine (linmodel hS first_line (fun _ => SupT.zero) le_rfl (d := 23) (by norm_num) (by norm_num)).congr'
      fun C => ?_
    rw [per_zero' C.P_pos, mul_zero, sub_zero]; rfl
  by_cases hi1 : i = (1, 1)
  · refine h1.congr' fun C => ?_
    rw [co_ZW, ite_eq_left hi1, hi1]
  · by_cases hi2 : i = (1, -1)
    · refine h1.conj.congr' fun C => ?_
      rw [co_ZW, ite_eq_right hi1, ite_eq_left hi2, hi2]
      exact (Config.LZl_conj (C := C) (hS.sym.conjZ C) (hS.inX.supZ C) (1, 1) (wave_zw.supZ C)).symm
    · refine RingF.of_negl (Negl.zero.congr' fun C => ?_)
      rw [co_ZW, ite_eq_right hi1, ite_eq_right hi2, Config.LZl_zero]

end MHD
