/-
Section 8.1 of the paper: the values (8.1) of the base flow in the core, during the second stage.
-/
import Mhd.Stage2.Base

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- A periodic function is determined by its values in the central period. -/
theorem PerT.eval_redT {P : ℝ} {F : Prof} (h : PerT P F) (t x y θ : ℝ) :
    F ![t, x, y, θ] = F ![t, x, y, redT P θ] := by
  have h2 := perT_iff'.1 h
  have hnat : ∀ (n : ℕ) (θ : ℝ), F ![t, x, y, θ + P * n] = F ![t, x, y, θ] := by
    intro n
    induction n with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have : θ + P * ((n + 1 : ℕ) : ℝ) = (θ + P * n) + P := by push_cast; ring
      rw [this, h2, ih]
  rw [redT]
  obtain ⟨m, hm⟩ := (round (θ / P)).eq_nat_or_neg
  rcases hm with hm | hm
  · rw [hm, ← hnat m (θ - P * ((m : ℤ) : ℝ))]; congr 2; push_cast; ring_nf
  · rw [hm, ← hnat m θ]; congr 2; push_cast; ring_nf

/-! ### Functions that vanish in the core -/

/-- `F` vanishes in the core. -/
def VanC (C : Config k) (F : Prof) : Prop := ∀ t x y θ : ℝ, InK C t x y θ → F ![t, x, y, θ] = 0

theorem isOpen_InK (C : Config k) :
    IsOpen {q : Pt 4 | q 0 ∈ J2 C ∧ |q 1| < 1 / 2 ∧ |q 2| < 1 / 2 ∧ |q 3| < C.L - 1} := by
  have o0 : IsOpen {q : Pt 4 | q 0 ∈ J2 C} := isOpen_Ioo.preimage (continuous_apply 0)
  have ol : ∀ (i : Fin 4) (r : ℝ), IsOpen {q : Pt 4 | |q i| < r} := fun i r =>
    isOpen_lt (continuous_apply i).abs continuous_const
  exact o0.inter ((ol 1 _).inter ((ol 2 _).inter (ol 3 _)))

theorem VanC.zero {C : Config k} : VanC C 0 := fun _ _ _ _ _ => rfl
theorem VanC.add {C : Config k} {F G : Prof} (h : VanC C F) (h' : VanC C G) : VanC C (F + G) :=
  fun t x y θ hK => by rw [coe_add, Pi.add_apply, h t x y θ hK, h' t x y θ hK, add_zero]
theorem VanC.mul_left {C : Config k} {F : Prof} (h : VanC C F) (G : Prof) : VanC C (G * F) :=
  fun t x y θ hK => by rw [coe_mul, Pi.mul_apply, h t x y θ hK, mul_zero]
theorem VanC.mul_right {C : Config k} {F : Prof} (h : VanC C F) (G : Prof) : VanC C (F * G) :=
  fun t x y θ hK => by rw [coe_mul, Pi.mul_apply, h t x y θ hK, zero_mul]
theorem VanC.neg {C : Config k} {F : Prof} (h : VanC C F) : VanC C (-F) := by
  have := h.mul_left (-1); rwa [neg_one_mul] at this
theorem VanC.sub {C : Config k} {F G : Prof} (h : VanC C F) (h' : VanC C G) : VanC C (F - G) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem VanC.toK {C : Config k} {F : Prof} (h : VanC C F) : VanK C F := fun t x y θ hK _ => h t x y θ hK
theorem VanC.sum {C : Config k} {ι : Type*} {s : Finset ι} {F : ι → Prof} (h : ∀ i ∈ s, VanC C (F i)) :
    VanC C (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VanC.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem VanK.neg {C : Config k} {F : Prof} (h : VanK C F) : VanK C (-F) := by
  have := h.mul_left (-1); rwa [neg_one_mul] at this
theorem VanK.sub {C : Config k} {F G : Prof} (h : VanK C F) (h' : VanK C G) : VanK C (F - G) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem VanK.sum {C : Config k} {ι : Type*} {s : Finset ι} {F : ι → Prof} (h : ∀ i ∈ s, VanK C (F i)) :
    VanK C (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VanK.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem VanC.pd {C : Config k} {F : Prof} (h : VanC C F) (i : Fin 4) : VanC C (pd i F) := by
  intro t x y θ hK
  have h1 : ⇑F =ᶠ[𝓝 ![t, x, y, θ]] ⇑(0 : Prof) := by
    filter_upwards [(isOpen_InK C).mem_nhds hK] with q hq
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
    exact h t x y θ hq
  have h2 := (D_congr_of_eventuallyEq h1 (Pi.single i 1)).eq_of_nhds
  rw [pd_eq, h2, map_zero]; rfl

theorem VanC.dl {C : Config k} {F : Prof} (h : VanC C F) (ℓ : ℤ) (c : Fin 2) : VanC C (C.dl ℓ c F) := by
  rw [Config.dl_eq, Config.dd_eq]
  exact (((h.pd 3).mul_left _).add ((h.pd (zi c)).mul_left _)).add (h.mul_left _)
theorem VanK.dl {C : Config k} {F : Prof} (h : VanK C F) (ℓ : ℤ) (c : Fin 2) : VanK C (C.dl ℓ c F) := by
  rw [Config.dl_eq, Config.dd_eq]
  exact (((h.pd 3).mul_left _).add ((h.pd (zi c)).mul_left _)).add (h.mul_left _)
theorem VanC.lpl {C : Config k} {F : Prof} (h : VanC C F) (ℓ : ℤ) : VanC C (C.lpl ℓ F) :=
  ((((h.dl ℓ 0).dl ℓ 0).mul_left _).add (((h.dl ℓ 1).dl ℓ 0).mul_left _)).add
    (((h.dl ℓ 1).dl ℓ 1).mul_left _)

/-! ### The base flow -/

/-- The cut-off near the rings. -/
def kB1 (C : Config k) : Prof := czz * per C.P k4
/-- The cut-off in the core. -/
def kB2 (C : Config k) : Prof := czz * (1 - farc C)
/-- `U₀`, extended by periodicity. -/
def UP (C : Config k) : Prof := per C.P uloc
/-- `W₀'`, extended by periodicity. -/
def WP (C : Config k) : Prof := per C.P wloc

theorem isO_kB1 : IsO F2 (fun C : Config k => kB1 C) (Wt 0 one1) :=
  isO_czz.coef_mul (isO_k4.per_one fun _ => supT_k4) (by norm_num)
theorem isO_UP : IsO F2 (fun C : Config k => UP C) (Wt 0 one1) := isO_uloc.per_one fun _ => supT_uloc
theorem isO_WP : IsO F2 (fun C : Config k => WP C) (Wt 0 one1) := isO_wloc.per_one fun _ => supT_wloc
theorem perT_UP (C : Config k) : PerT C.P (UP C) := perT_per (perOK5 C supT_uloc)
theorem perT_WP (C : Config k) : PerT C.P (WP C) := perT_per (perOK5 C supT_wloc)

theorem isO_farc : IsO F2 (fun C : Config k => farc C) (Wt 0 one1) := by
  have h1 : IsO F2 (fun C : Config k => (lift 3 (chic (C.L - 2)) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
    refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun n => ?_
    obtain ⟨B, _, hB⟩ := exists_bound_chic n
    refine ⟨1, ?_⟩
    filter_upwards [ev_const_le_L (k := k) B] with C hC p _
    have hc : (F2 (k := k)).cost C 3 = 1 := rfl
    rw [hc, one_pow, one_mul, Wt_one, zpow_zero, mul_one, pow_one]
    exact (hB n le_rfl _ _).trans hC
  exact (isO_one.sub ((h1.ofReal).per' (Eventually.of_forall perOK_far) thInd_one)).congr' fun _ => rfl

theorem isO_kB2 : IsO F2 (fun C : Config k => kB2 C) (Wt 0 one1) :=
  isO_czz.coef_mul (isO_one.sub isO_farc) (by norm_num)

section Base

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ}

theorem isO_frz_Bo (hS : InX 0 A Z) : IsO F2 (fun C => frz C.tB (C.Bo (Z C))) (Wt 210 one1) := by
  have h1 := (hS.clZ.wt_mono wle_ww_one).NS (s := 0) ev_J1_sub thInd_one
  have h2 := (hS.clM.Sl (s := 1) ev_J1_sub timeW_ww fun C => (hS.supZ C).nav).wt_mono wle_ww_one
  exact ((h1.up (by norm_num)).add (h2.of_eq (by norm_num))).frzB

/-- `d₂Φ^b = O(Λ^{-149})`. -/
theorem isO_dd1_Bo (hS : InX 0 A Z) : IsO F2 (fun C => C.dd 1 (C.Bo (Z C))) (Wt (-149) one1) := by
  have h1 := ((hS.ddBo 1).wt_mono wle_ww_one).freeze (d := -149) (by norm_num)
  have h2 := ((isO_frz_Bo hS).pdz (i := 2) (by decide)).νi2 (d := 0) (by norm_num)
  refine (h1.add (h2.of_eq (by norm_num))).congr' fun C => ?_
  rw [Config.frz_dd1]; ring

/-- `d₂Z^b = O(Λ^{-149})`. -/
theorem isO_dd1_Zb (hS : InX 0 A Z) : IsO F2 (fun C => C.dd 1 (Z C)) (Wt (-149) one1) := by
  have h0 := hS.clZ.wt_mono wle_ww_one
  have h1 := (h0.dd (s := 0) ev_J1_sub 1).freeze (d := -149) (by norm_num)
  have h2 := ((h0.frzB).pdz (i := 2) (by decide)).νi2 (d := 0) (by norm_num)
  refine (h1.add (h2.of_eq (by norm_num))).congr' fun C => ?_
  rw [Config.frz_dd1]; ring

theorem isO_frz_av (hS : InX 0 A Z) : IsO F2 (fun C => frz C.tB (C.av (Z C))) (Wt (-149) one1) := by
  have h1 := (hS.clM.wt_mono wle_ww_one).frzB
  have h2 := (h1.νi2 (d := 0) (by norm_num)).νi2 (d := 0) (by norm_num)
  refine (h2.of_eq (by norm_num)).congr' fun C => ?_
  have hν := Config.ν_mul_inv4 (C := C)
  rw [Config.nav, map_mul, map_pow, frz_const]
  linear_combination frz C.tB (C.av (Z C)) * (const ((C.ν : ℝ) : ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) + 1) * hν

/-- `d₁Φ^b(t_B) = 𝖨Z^b(t_B) + O(Λ^{-149})`. -/
theorem isO_frz_dd0_Bo (hS : InX 0 A Z) :
    IsO F2 (fun C => frz C.tB (C.dd 0 (C.Bo (Z C))) - C.In (frz C.tB (Z C))) (Wt (-149) one1) := by
  have h1 := (isO_frz_NS (hS.clZ.wt_mono wle_ww_one)).pdz (i := 3) (by decide)
  have h2 := ((isO_frz_Bo hS).pdz (i := 1) (by decide)).νi2 (d := 0) (by norm_num)
  refine (h1.add (h2.of_eq (by norm_num))).congr' fun C => ?_
  have hp : PerT C.P (frz C.tB (Z C)) := perT_iff'.2 fun t x y θ => by
    rw [frz_vec, frz_vec]; exact perT_iff'.1 (hS.perZ C) _ _ _ _
  have e1 : pd 3 (C.In (C.In (frz C.tB (Z C)))) = C.In (frz C.tB (Z C)) := by
    rw [Config.pd3_In hp.In, Config.av_In hp, sub_zero]
  have e2 : pd 3 (frz C.tB (C.Sl (C.nav (Z C)))) = 0 := by
    have h3 : pd 3 (C.Sl (C.nav (Z C))) = 0 := Config.slow_Sl _
    rw [pd_frz_ne _ _ (by decide), h3, map_zero]
  have e3 : frz C.tB (C.Bo (Z C)) = frz C.tB (C.NS (Z C)) + frz C.tB (C.Sl (C.nav (Z C))) := by
    rw [Config.Bo, map_add]
  rw [Config.frz_dd0, map_sub, e1]
  nth_rewrite 2 [e3]
  rw [map_add, e2]; ring

/-- The value of `𝖨Z^b(t_B)` near the rings. -/
theorem kB1_In (hS : Stage1 n A0 A Z) {C : Config k} (hL : 6 ≤ C.L) :
    kB1 C * (C.In (frz C.tB (Z C)) - UP C) = -(czz * per C.P tloc * frz C.tB (C.av (Z C))) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  change czz _ * per C.P k4 _ * (C.In (frz C.tB (Z C)) _ - per C.P uloc _) =
    -(czz _ * per C.P tloc _ * frz C.tB (C.av (Z C)) _)
  rw [per_vec (perOK5 C supT_k4), per_vec (perOK5 C supT_uloc), per_vec (perOK5 C supT_tloc)]
  set θ' := redT C.P θ with hθ'
  have v1 : k4 ![t, x, y, θ'] = ((cut 3 4 θ' : ℝ) : ℂ) := rfl
  have v2 : tloc ![t, x, y, θ'] = ((θ' * cut 3 4 θ' : ℝ) : ℂ) := rfl
  have v3 : uloc ![t, x, y, θ'] = ((U0 θ' * cut 4 5 θ' : ℝ) : ℂ) := rfl
  by_cases hxy : 3 / 8 ≤ |x| ∨ 3 / 8 ≤ |y|
  · rw [czz_zero hxy]; ring
  rw [not_or, not_le, not_le] at hxy
  by_cases h4 : 4 ≤ |θ'|
  · rw [v1, v2, cut_eq_zero (by norm_num) (by norm_num) h4]; push_cast; ring
  rw [not_le] at h4
  have hp : PerT C.P (C.In (Z C)) := (hS.inX.perZ C).In
  have e1 : C.In (frz C.tB (Z C)) ![t, x, y, θ] = ((U0 θ' : ℝ) : ℂ) - θ' * C.av (Z C) ![C.tB, x, y, θ'] := by
    rw [← Config.frz_In, frz_vec, hp.eval_redT, hS.tarI C x y θ' (by linarith)]
    rw [chi1_eq_one (p := ![C.tB, x, y, θ']) (by exact (by linarith [hxy.1] : |x| ≤ 1 / 2))
      (by exact (by linarith [hxy.2] : |y| ≤ 1 / 2)), one_mul]
  have e2 : frz C.tB (C.av (Z C)) ![t, x, y, θ] = C.av (Z C) ![C.tB, x, y, θ'] := by
    rw [frz_vec]; exact (Config.slow_av (hS.inX.perZ C)).eval _ _ _ _ _
  rw [v1, v2, v3, e1, e2, cut_eq_one (r := 4) (R := 5) (by norm_num) (by norm_num) h4.le]
  push_cast; ring

/-- **(8.1): `d₁Φ^b = U₀ + O(Λ^{-149})` near the rings.** -/
theorem isO_dd0_Bo (hS : Stage1 n A0 A Z) :
    IsO F2 (fun C => kB1 C * (C.dd 0 (C.Bo (Z C)) - UP C)) (Wt (-149) one1) := by
  have h1 := ((hS.inX.ddBo 0).wt_mono wle_ww_one).freeze (d := -149) (by norm_num)
  have h2 := isO_frz_dd0_Bo hS.inX
  have h3 := ((isO_czz.coef_mul (isO_tloc.per_one fun _ => supT_tloc) (d := 0) (by norm_num)).coef_mul
    (isO_frz_av hS.inX) (d := -149) (by norm_num)).neg
  refine ((isO_kB1.coef_mul (h1.add h2) (d := -149) (by norm_num)).add h3).congr ?_
  filter_upwards [ev_const_le_L (k := k) 6] with C hL p _
  refine Eventually.of_forall fun q => congrArg (fun F : Prof => F q) ?_
  rw [← kB1_In hS hL]; ring

/-- **(8.1): `d₁Z^b = W₀' + O(Λ^{-149})` in the core.** -/
theorem isO_dd0_Zb (hS : Stage1 n A0 A Z) :
    IsO F2 (fun C => kB2 C * (C.dd 0 (Z C) - WP C)) (Wt (-149) one1) := by
  have h0 := hS.inX.clZ.wt_mono wle_ww_one
  have h1 := (h0.dd (s := 0) ev_J1_sub 0).freeze (d := -149) (by norm_num)
  have h2 := ((h0.frzB).pdz (i := 1) (by decide)).νi2 (d := 0) (by norm_num)
  refine (isO_kB2.coef_mul (h1.add (h2.of_eq (by norm_num))) (d := -149) (by norm_num)).congr ?_
  filter_upwards [ev_const_le_L (k := k) 6] with C hL p _
  refine Eventually.of_forall fun q => congrArg (fun F : Prof => F q) ?_
  have key : kB2 C * (pd 3 (frz C.tB (Z C)) - WP C) = 0 := by
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    change czz _ * (1 - farc C _) * (pd 3 (frz C.tB (Z C)) _ - per C.P wloc _) = 0
    by_cases hxy : 3 / 8 ≤ |x| ∨ 3 / 8 ≤ |y|
    · rw [czz_zero hxy]; ring
    rw [not_or, not_le, not_le] at hxy
    by_cases h4 : C.L - 2 ≤ |redT C.P θ|
    · rw [farc_one C (p := ![t, x, y, θ]) h4]; ring
    rw [not_le] at h4
    have hp : PerT C.P (frz C.tB (Z C)) := perT_iff'.2 fun t x y θ => by
      rw [frz_vec, frz_vec]; exact perT_iff'.1 (hS.inX.perZ C) _ _ _ _
    rw [per_vec (perOK5 C supT_wloc), (hp.pd 3).eval_redT]
    have o1 : IsOpen {q : Pt 4 | |q 1| < 1 / 2 ∧ |q 2| < 1 / 2 ∧ |q 3| < C.L - 1} := by
      have ol : ∀ (i : Fin 4) (r : ℝ), IsOpen {q : Pt 4 | |q i| < r} := fun i r =>
        isOpen_lt (continuous_apply i).abs continuous_const
      exact (ol 1 _).inter ((ol 2 _).inter (ol 3 _))
    have e : ⇑(frz C.tB (Z C)) =ᶠ[𝓝 ![t, x, y, redT C.P θ]] ⇑(rc (lift 3 W0) : Prof) := by
      filter_upwards [o1.mem_nhds (show |x| < 1 / 2 ∧ |y| < 1 / 2 ∧ |redT C.P θ| < C.L - 1 from
        ⟨by linarith [hxy.1], by linarith [hxy.2], by linarith⟩)] with q hq
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
      rw [frz_vec, hS.tarZ C x y θ hq.2.2, chi1_eq_one (p := ![C.tB, x, y, θ]) hq.1.le hq.2.1.le, one_mul]
      rfl
    have e2 := (D_congr_of_eventuallyEq e (Pi.single 3 1)).eq_of_nhds
    have e3 : pd 3 (rc (lift 3 W0) : Prof) = wloc := by rw [pd_ofReal, pd_lift_self]; rfl
    change pd 3 (frz C.tB (Z C)) _ = pd 3 (rc (lift 3 W0) : Prof) _ at e2
    rw [e2, e3, sub_self, mul_zero]
  rw [Config.frz_dd0]
  linear_combination -key

/-- In the core the magnetic part of the base flow vanishes. -/
theorem vanC_Ab (hS : Stage1 n A0 A Z) (C : Config k) : VanC C (A C) := fun t x y θ hK =>
  (hS.core C t x y θ ⟨hK.1.1.le, hK.2⟩).1

/-- In the core, and outside of the rings, the vorticity of the base flow is constant. -/
theorem vanK_pd_Zb (hS : Stage1 n A0 A Z) (C : Config k) (i : Fin 4) : VanK C (pd i (Z C)) := by
  intro t x y θ hK hθ
  have ol : IsOpen {q : Pt 4 | |q 3| < 2} := isOpen_lt (continuous_apply 3).abs continuous_const
  have og : IsOpen {q : Pt 4 | 3 < |q 3|} := isOpen_lt continuous_const (continuous_apply 3).abs
  have key : ∃ c : ℂ, ⇑(Z C) =ᶠ[𝓝 ![t, x, y, θ]] ⇑(const c : Prof) := by
    rcases hθ with h | h
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_InK C).mem_nhds hK, ol.mem_nhds h] with q hq hq2
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
      exact (hS.core C t x y θ ⟨hq.1.1.le, hq.2⟩).2.1 hq2
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_InK C).mem_nhds hK, og.mem_nhds h] with q hq hq2
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
      exact (hS.core C t x y θ ⟨hq.1.1.le, hq.2⟩).2.2 hq2
  obtain ⟨c, hc⟩ := key
  have h2 := (D_congr_of_eventuallyEq hc (Pi.single i 1)).eq_of_nhds
  rw [pd_eq, h2, D_const]; rfl

theorem vanK_dd_Zb (hS : Stage1 n A0 A Z) (C : Config k) (c : Fin 2) : VanK C (C.dd c (Z C)) := by
  rw [Config.dd_eq]
  exact ((vanK_pd_Zb hS C 3).mul_left _).add ((vanK_pd_Zb hS C (zi c)).mul_left _)

end Base

end MHD
