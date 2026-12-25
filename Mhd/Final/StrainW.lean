/-
Section 9.6 of the paper: the contribution of the first wave to the strain, (9.12).
-/
import Mhd.Final.StrainP

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem dl_const_mul (C : Config k) (ℓ : ℤ) (c : Fin 2) (a : ℂ) (F : Prof) :
    C.dl ℓ c (const a * F) = const a * C.dl ℓ c F := by
  rw [Config.dl_eq, Config.dl_eq, Config.dd_eq, Config.dd_eq]
  simp only [pd_mul, pd_const]; ring

/-- `-r χ_c χ_w γ`, extended by periodicity: the main part of the stream function of the first wave. -/
def Uw (C : Config k) : Prof := per C.P (lift 3 (chcC C.L) * uwl C)

theorem isO_Dzw : IsO F2 (fun C : Config k => C.Dp (C.al 1) (zw C) - Uw C) (Wt (-177) one1) := by
  have h := (first_line (k := k)).inv (-177)
  refine h.congr' fun C => ?_
  rw [Nat.cast_one]; rfl

/-- `d₂²𝓑¹Z^w = -κ₀²·(-r χ_w γ) + O(Λ^{-177})`. -/
theorem isO_Kw : IsO F2 (fun C : Config k => C.dl 1 1 (C.dl 1 1 (C.Bl 1 (zw C))) + const ((C.k0 ^ 2 : ℝ) : ℂ) * Uw C)
    (Wt (-177) one1) := by
  have h1 : IsO F2 (fun C : Config k => zw C) (Wt (-28) wd) := wave_zw.wd
  have h2 := h1.Bl_wd one_ne_zero
  have e1 := h2.dl1_sub 1
  have e2 := e1.dl 1 1
  have e3 := h1.Bl_sub one_ne_zero
  have ii := isO_ik (k := k) (𝓕 := F2) 1
  have iq : IsO F2 (fun C : Config k => (const (C.ik 1) * const (C.ik 1) : Prof)) (Wt 0 one1) := ii.coef_mul ii (by norm_num)
  have t1 := (e2.wd_one).up (b := -177) (by norm_num)
  have t2 := (ii.coef_mul e1.wd_one (d := -177) (by norm_num))
  have t3 := (iq.coef_mul e3.wd_one (d := -177) (by norm_num))
  have t4 := (iq.coef_mul (isO_Dzw (k := k)) (d := -177) (by norm_num))
  refine (((t1.add t2).add t3).add t4).congr' fun C => ?_
  have hs : (const ((C.k0 ^ 2 : ℝ) : ℂ) : Prof) = -(const (C.ik 1) * const (C.ik 1)) := by
    rw [← map_mul, ik_sq, map_neg, neg_neg, Config.al]
    congr 2
    norm_num
  have hd : C.dl 1 1 (C.dl 1 1 (C.Bl 1 (zw C)) - const (C.ik 1) * C.Bl 1 (zw C)) =
      C.dl 1 1 (C.dl 1 1 (C.Bl 1 (zw C))) - const (C.ik 1) * C.dl 1 1 (C.Bl 1 (zw C)) := by
    rw [sub_eq_add_neg, Config.dl_add, Config.dl_neg, dl_const_mul, ← sub_eq_add_neg]
  rw [hd, hs]; ring

/-- The value at the origin. -/
theorem Uw_P0 (C : Config k) (hg : gam C.μ 0 = 1) (hL : 1 ≤ C.L) (t : ℝ) : Uw C (P0 t) = ((-C.r : ℝ) : ℂ) := by
  have o1 : PerOK C.P (lift 3 (chcC C.L) * uwl C) := perOK_L C ((supT_chcC C.L).mul_right _)
  have h0 : redT C.P 0 = 0 := by rw [redT]; simp
  rw [Uw, P0, per_vec o1, h0]
  change ((chic C.L 0 : ℝ) : ℂ) * (((-C.r : ℝ) : ℂ) * ((cutz (1 / 8) (1 / 4) ![t, 0, 0, 0] : ℝ) : ℂ) * gam C.μ 0) = _
  rw [chic_one (by rw [abs_zero]; linarith), hg, cutz_vec, cut_eq_one (by norm_num) (by norm_num) (by norm_num)]
  simp

namespace LayerData

variable (D : LayerData k)

/-- The contribution of the first wave to `d₂²Φ`. -/
def WB (C : Config k) (i : ℕ × ℤ) : Prof := C.dl i.2 1 (C.dl i.2 1 (C.Bl i.2 ((ZW C).co i)))

theorem WB_zero (C : Config k) {i : ℕ × ℤ} (h : i ∉ Iw) : WB C i = 0 := by
  rw [WB, ZW_zero C h, Config.Bl_zero, Config.dl_zero_fn, Config.dl_zero_fn]

theorem WB_one (C : Config k) : WB C (1, 1) = C.dl 1 1 (C.dl 1 1 (C.Bl 1 (zw C))) := by
  rw [WB, co_ZW, ite_eq_left rfl]

theorem WB_neg (C : Config k) : WB C (1, -1) = SF.conj (C.dl 1 1 (C.dl 1 1 (C.Bl 1 (zw C)))) := by
  rw [WB, co_ZW, ite_eq_right (by decide), ite_eq_left rfl]
  change C.dl (-1) 1 (C.dl (-1) 1 (C.Bl (-1) (SF.conj (zw C)))) = _
  rw [Config.Bl_conj (wave_zw.supZ C), Config.dl_conj, Config.dl_conj]

theorem zero_nI : (0 : ℕ × ℤ) ∉ Iw := fun h => (Iw_ne h).1 rfl

theorem gB_split (C : Config k) {i : ℕ × ℤ} (h : i ≠ 0) : D.gB C 1 1 i - WB C i =
    C.dl i.2 1 (C.dl i.2 1 (C.Bl i.2 ((D.Zw C - ZW C).co i))) := by
  have h1 : SupZ 1 ((D.Zw C - ZW C).co i) := D.h2.near.zZ C i
  have h2 : SupZ 1 ((ZW C).co i) := ((wave_ZW i).supZ C).mono (by norm_num)
  have e : (D.Zw C).co i = (D.Zw C - ZW C).co i + (ZW C).co i := by rw [Fm.co_sub, sub_add_cancel]
  rw [gB, D.Zt_ne C h, e, Config.Bl_add h1 h2, Config.dl_add, Config.dl_add, WB, add_sub_cancel_right]

/-- **(9.12), for the functions of the profiles**: the strain is that of the first wave. -/
theorem isO_Sd_sub : IsO (fr4 J2 185) (fun C => D.Sd C 1 1 - (WB C (1, 1) * C.wP + WB C (1, -1) * C.wP)) (Wt (-32) one1) := by
  have h1 : IsO (fr4 J2 185) (fun C => ∑ i ∈ D.Is, (D.gB C 1 1 i - WB C i) * C.wP ^ i.1) (Wt (-32) one1) := by
    refine IsO.sum (F := fun i C => (D.gB C 1 1 i - WB C i) * C.wP ^ i.1) (Eventually.of_forall fun C p _ => by
      rw [Wt_one]; exact (Λz_pos C _).le) fun i _ => ?_
    by_cases hi : i = 0
    · have h2 : IsO F2 (fun C => D.gB C 1 1 i - WB C i) (Wt (-32) one1) :=
        ((D.isO_gB0 (a := 1) (b := 1) (Or.inl rfl)).up (b := -32) (by norm_num)).congr' fun C => by
          rw [hi, WB_zero C zero_nI, sub_zero]
      exact h2.f185.coef_mul (isO_wP4.pow0 _) (by norm_num)
    · have h2 : IsO F2 (fun C => D.gB C 1 1 i - WB C i) (Wt (-32) one1) := by
        refine (((D.h2.near.dlB i 1).dl i.2 1).up ?_).congr' fun C => (D.gB_split C hi).symm
        have := (ea_mem i.1).2
        rw [exX]; linarith
      exact h2.f185.coef_mul (isO_wP4.pow0 _) (by norm_num)
  refine h1.congr' fun C => ?_
  have hsub : Iw ⊆ D.Is := fun i hi => Finset.mem_insert.2 (Or.inr (Finset.mem_union_right _ hi))
  have e1 : ∑ i ∈ D.Is, WB C i * C.wP ^ i.1 = WB C (1, 1) * C.wP + WB C (1, -1) * C.wP := by
    rw [← Finset.sum_subset hsub fun i _ hi => by rw [WB_zero C hi, zero_mul], Iw,
      Finset.sum_pair (by decide), pow_one]
  rw [← e1, Sd, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The strain, up to `O(Λ^{-32})`. -/
theorem isO_Hs_main : IsO (fr4 J2 185) (fun C => D.Hs C 1 1 +
    const ((C.k0 ^ 2 : ℝ) : ℂ) * (Uw C + SF.conj (Uw C)) * C.wP) (Wt (-32) one1) := by
  have a1 := D.isO_Hs_sub
  have a2 := D.isO_Sd_sub
  have a3 := (isO_Kw (k := k)).f185.coef_mul isO_wP4 (d := -32) (by norm_num)
  have a4 := (isO_Kw (k := k)).conj.f185.coef_mul isO_wP4 (d := -32) (by norm_num)
  refine (((a1.add a2).add a3).add a4).congr' fun C => ?_
  rw [WB_one, WB_neg, map_add, map_mul, conj_constR]; ring

end LayerData

end MHD
