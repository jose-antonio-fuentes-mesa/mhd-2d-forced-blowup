/-
Section 9.6 of the paper: the second derivatives of the layer at the origin, as functions of the profiles.
-/
import Mhd.Final.CoreVort

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- The origin of the variables `(z, θ)`. -/
def P0 (t : ℝ) : Pt 4 := ![t, 0, 0, 0]

theorem gz_org (C : Config k) (a : Fin 2) (t : ℝ) : C.gz a (org t) = 0 := by
  change C.Λ * (C.psiiT a 0 t * 0 + C.psiiT a 1 t * 0) = 0
  ring

theorem gsh_org (C : Config k) (t : ℝ) : (fun i => C.gsh i (org t)) = P0 t := by
  have e2 : (fun i => C.gsl i (org t)) = ![t, 0, 0, 0] := by
    ext i
    fin_cases i
    · rfl
    · exact gz_org C 0 t
    · exact gz_org C 1 t
    · rfl
  ext i
  fin_cases i
  · rfl
  · exact gz_org C 0 t
  · exact gz_org C 1 t
  · change C.ν * C.YY 0 (fun i => C.gsl i (org t)) = 0
    rw [e2, YY_zero, mul_zero]

theorem sh_org (C : Config k) (F : Prof) (t : ℝ) : C.sh F (org t) = F (P0 t) := by
  change F (fun i => C.gsh i (org t)) = _
  rw [gsh_org]

theorem Eph_P0 (C : Config k) (ℓ : ℤ) (t : ℝ) : C.Eph ℓ (P0 t) = 1 := by
  have h : C.vth (P0 t) = 0 := by
    change C.ν * C.k0 * C.YY 1 (P0 t) = 0
    rw [P0, YY_zero, mul_zero]
  rw [Config.Eph_apply, h]; simp

/-- Functions of time in the two frames. -/
theorem isO_time_to4 {J : Config k → Set ℝ} {c : ℕ} {a : ℤ} {f : Config k → SF ℝ ℝ}
    (h : IsO (fr3 J c) (fun C => (lift 0 (f C) : SF3 ℝ)) (Wt a one1)) :
    IsO (fr4 J c) (fun C => (lift 0 (f C) : SF (Pt 4) ℝ)) (Wt a one1) := by
  refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C a).le) fun l => ?_
  obtain ⟨N, hN⟩ := h (List.replicate l 0)
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  have hr : ∀ j ∈ List.replicate l (0 : Fin 3), j = 0 := fun j hj => List.eq_of_mem_replicate hj
  have hz : ∀ a : Fin 2, |C.gz a (org (p 0))| < 4 := fun a => by rw [gz_org]; norm_num
  have h1 := hC (org (p 0)) ⟨hp.1, hz 0, hz 1⟩
  rw [pdw_lift, ite_eq_left hr, lift_apply, wcost_replicate _ hr, List.length_replicate, Wt_one] at h1
  rw [fr4_cost_zero, Wt_one]; exact h1

theorem isO_wP4 : IsO (fr4 J2 185) (fun C : Config k => C.wP) (Wt 0 one1) :=
  (isO_time_to4 (isO_wT (k := k) J2_le)).ofReal

/-- The class with a larger cost for the derivatives in time. -/
theorem IsO.f185 {F : Fam k 4 ℂ} {a : ℤ} (h : IsO F2 F (Wt a one1)) : IsO (fr4 J2 185) F (Wt a one1) :=
  h.mono_J (Eventually.of_forall fun _ => Subset.rfl) (by norm_num)

/-! ### The second derivatives -/

namespace LayerData

variable (D : LayerData k) (C : Config k)

/-- The indices of all the components. -/
def Is : Finset (ℕ × ℤ) := insert 0 (D.I ∪ Iw)

/-- The component `i` of `d_a d_b Φ`. -/
def gB (a b : Fin 2) (i : ℕ × ℤ) : Prof := C.dl i.2 a (C.dl i.2 b (C.Bl i.2 ((D.Zt C).co i)))

/-- The function `d_a d_b Φ`, without the oscillating factors. -/
def Sd (a b : Fin 2) : Prof := ∑ i ∈ D.Is, D.gB C a b i * C.wP ^ i.1

theorem supZt : Fm.Sup D.Is (D.Zt C) := (D.wx_t.supZ C).mono (by
  intro i hi
  rcases Finset.mem_insert.1 hi with h | h
  · exact Finset.mem_insert.2 (Or.inl h)
  · exact Finset.mem_insert.2 (Or.inr (Finset.mem_union_left _ h)))

theorem dd_Phi (a b : Fin 2) {t : ℝ} (ht : t ∈ J2 C) : C.dd a (C.dd b (D.Phi C)) (P0 t) = D.Sd C a b (P0 t) := by
  have n1 := (D.near_2 (C := C) (p := P0 t) ht.1).1
  have hs : Fm.Sup D.Is (C.Dd a (C.Dd b (C.BF (D.Zt C)))) := fun i hi => by
    rw [Config.co_Dd, Config.co_Dd, Config.Sup_BF (D.supZt C) i hi, Config.dl_zero_fn, Config.dl_zero_fn]
  rw [(Config.ev_dd (Config.ev_dd n1 b) a).eq_of_nhds, ← Config.Ev_Dd C.dd_wP, ← Config.Ev_Dd C.dd_wP,
    Config.Ev_eq hs, Sd, SF.sum_apply, SF.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_mul, coe_mul, coe_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Eph_P0, mul_one, Config.co_Dd,
    Config.co_Dd, Config.co_BF, gB]

/-- `Γ⁻¹ ∂_i ∂_j` of the layer at `x = 0`. -/
def Hs (i j : Fin 2) : Prof :=
  rc (C.psii 0 i) * rc (C.psii 0 j) * D.Sd C 0 0 + rc (C.psii 0 i) * rc (C.psii 1 j) * D.Sd C 0 1 +
    rc (C.psii 1 i) * rc (C.psii 0 j) * D.Sd C 1 0 + rc (C.psii 1 i) * rc (C.psii 1 j) * D.Sd C 1 1

theorem _root_.MHD.pdxx_sh (F : Prof) (i j : Fin 2) : pd (xi i) (pd (xi j) (C.sh F)) =
    const ((C.lam : ℝ) : ℂ) ^ 2 * (C.pc 0 i * C.pc 0 j * C.sh (C.dd 0 (C.dd 0 F)) +
      C.pc 0 i * C.pc 1 j * C.sh (C.dd 0 (C.dd 1 F)) + C.pc 1 i * C.pc 0 j * C.sh (C.dd 1 (C.dd 0 F)) +
      C.pc 1 i * C.pc 1 j * C.sh (C.dd 1 (C.dd 1 F))) := by
  rw [Config.pdx_sh']
  simp only [pd_mul, map_add, pd_const, Config.pdx_pc, Config.pdx_sh', mul_zero, add_zero]
  ring

theorem dxx_phi1 (i j : Fin 2) {t : ℝ} (ht : t ∈ J2 C) :
    pd (xi i) (pd (xi j) (D.phi1 C)) (org t) = ((C.Γ : ℝ) : ℂ) * D.Hs C i j (P0 t) := by
  have hc : ∀ (l : Fin 3) (c : ℂ) (G : SF3 ℂ), pd l (const c * G) = const c * pd l G := fun l c G => by
    rw [pd_mul, pd_const]; ring
  have hp : ∀ a b : Fin 2, C.pc a b (org t) = ((C.psiiT a b t : ℝ) : ℂ) := fun _ _ => rfl
  have hq : ∀ a b : Fin 2, (rc (C.psii a b) : Prof) (P0 t) = ((C.psiiT a b t : ℝ) : ℂ) := fun a b => by
    rw [← C.lift_psiiT]; rfl
  have e : ((C.Γ : ℝ) : ℂ) = ((C.ampl : ℝ) : ℂ) * ((C.lam : ℝ) : ℂ) ^ 2 := by
    rw [← C.ampl_mul]; push_cast; ring
  rw [phi1, hc, hc, pdxx_sh, e, Hs]
  simp only [coe_mul, coe_add, coe_pow, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, const_apply, sh_org, hp, hq,
    D.dd_Phi C _ _ ht]
  ring

/-! ### The size of the second derivatives -/

theorem Zt_zero : (D.Zt C).co 0 = D.Z C := by
  have h4 : (D.Zw C).co 0 = 0 := D.h2.cl.supZ C 0 fun h => by
    have h5 := (D.h2.pj 0 h).1
    change 1 ≤ 0 at h5
    omega
  rw [Zt, Fm.co_add, h4, co_io_zero, add_zero]

theorem Zt_ne {i : ℕ × ℤ} (h : i ≠ 0) : (D.Zt C).co i = (D.Zw C).co i := by
  rw [Zt, Fm.co_add, co_io_ne h, zero_add]

theorem gB_zero (a b : Fin 2) : D.gB C a b 0 = C.dd a (C.dd b (C.Bo (D.Z C))) := by
  have e : C.Bl 0 (D.Z C) = C.Bo (D.Z C) := by rw [Config.Bl, ite_eq_left rfl]
  rw [gB, Zt_zero]
  change C.dl 0 a (C.dl 0 b (C.Bl 0 (D.Z C))) = _
  rw [e, Config.dl_wave0, Config.dl_wave0]

theorem isO_gB (a b : Fin 2) (i : ℕ × ℤ) : IsO F2 (fun C => D.gB C a b i) (Wt 0 one1) :=
  (D.wx_t.dlB i b).dl i.2 a

/-- The base flow has almost no derivatives in the direction of `z₂`. -/
theorem isO_gB0 {a b : Fin 2} (h : a = 1 ∨ b = 1) : IsO F2 (fun C => D.gB C a b 0) (Wt (-149) one1) := by
  have h1 := isO_dd1_Bo D.h1.inX
  have key : ∀ c : Fin 2, IsO F2 (fun C => C.dd c (C.dd 1 (C.Bo (D.Z C)))) (Wt (-149) one1) := fun c =>
    (h1.dl 0 c).congr' fun C => by rw [Config.dl_wave0]
  by_cases hb : b = 1
  · exact (key a).congr' fun C => by rw [gB_zero, hb]
  · have ha : a = 1 := h.resolve_right hb
    have hb0 : b = 0 := by fin_cases b; exacts [rfl, absurd rfl hb]
    exact (key 0).congr' fun C => by rw [gB_zero, ha, hb0, C.dd_comm]

theorem isO_gBw (a b : Fin 2) {i : ℕ × ℤ} (h : i ≠ 0) : IsO F2 (fun C => D.gB C a b i) (Wt (-28) one1) := by
  refine (((D.h2.cl.dlB i b).dl i.2 a).up ?_).congr' fun C => by rw [gB, D.Zt_ne C h]
  have := (ea_mem i.1).2
  rw [exX]; linarith

theorem isO_Sd (a b : Fin 2) : IsO (fr4 J2 185) (fun C => D.Sd C a b) (Wt 0 one1) :=
  IsO.sum (F := fun i C => D.gB C a b i * C.wP ^ i.1) (Eventually.of_forall fun C p _ => by
    rw [Wt_one]; exact (Λz_pos C 0).le) fun i _ => (D.isO_gB a b i).f185.coef_mul (isO_wP4.pow0 i.1) (by norm_num)

theorem isO_Sd' {a b : Fin 2} (h : a = 1 ∨ b = 1) : IsO (fr4 J2 185) (fun C => D.Sd C a b) (Wt (-28) one1) := by
  refine IsO.sum (F := fun i C => D.gB C a b i * C.wP ^ i.1) (Eventually.of_forall fun C p _ => by
    rw [Wt_one]; exact (Λz_pos C _).le) fun i _ => ?_
  by_cases hi : i = 0
  · rw [hi]
    exact ((D.isO_gB0 h).up (b := -28) (by norm_num)).f185.coef_mul (isO_wP4.pow0 _) (by norm_num)
  · exact (D.isO_gBw a b hi).f185.coef_mul (isO_wP4.pow0 _) (by norm_num)

theorem isO_ps (i j : Fin 2) : IsO (fr4 J2 185) (fun C : Config k => (rc (C.psii i j) : Prof)) (Wt 0 one1) :=
  ((isO_psii (s := 185) i j).mono_J ev_J2_sub le_rfl).ofReal

theorem isO_ps_ne {i j : Fin 2} (h : i ≠ j) :
    IsO (fr4 J2 185) (fun C : Config k => (rc (C.psii i j) : Prof)) (Wt (-149) one1) :=
  (((isO_psii_sub (k := k) i j).congr' fun C => by rw [ite_eq_right h, map_zero, sub_zero]).ofReal (𝕜 := ℂ)).f185

/-- The strain in the direction of `x₂`, and the mixed derivative, are `O(Λ^{-28})`. -/
theorem isO_Hs (i : Fin 2) : IsO (fr4 J2 185) (fun C => D.Hs C i 1) (Wt (-28) one1) := by
  have h1 := ((isO_ps (k := k) 0 i).coef_mul (isO_ps_ne (k := k) (i := 0) (j := 1) (by decide)) (d := -149)
    (by norm_num)).coef_mul (D.isO_Sd 0 0) (d := -28) (by norm_num)
  have h2 := ((isO_ps (k := k) 0 i).coef_mul (isO_ps (k := k) 1 1) (d := 0) (by norm_num)).coef_mul
    (D.isO_Sd' (a := 0) (b := 1) (Or.inr rfl)) (d := -28) (by norm_num)
  have h3 := ((isO_ps (k := k) 1 i).coef_mul (isO_ps (k := k) 0 1) (d := 0) (by norm_num)).coef_mul
    (D.isO_Sd' (a := 1) (b := 0) (Or.inl rfl)) (d := -28) (by norm_num)
  have h4 := ((isO_ps (k := k) 1 i).coef_mul (isO_ps (k := k) 1 1) (d := 0) (by norm_num)).coef_mul
    (D.isO_Sd' (a := 1) (b := 1) (Or.inl rfl)) (d := -28) (by norm_num)
  exact ((h1.add h2).add h3).add h4

/-- `Γ⁻¹∂₂²` is `d₂²Φ`, up to a very small error. -/
theorem isO_Hs_sub : IsO (fr4 J2 185) (fun C => D.Hs C 1 1 - D.Sd C 1 1) (Wt (-32) one1) := by
  have p01 := isO_ps_ne (k := k) (i := 0) (j := 1) (by decide)
  have h1 := (p01.coef_mul p01 (d := -149) (by norm_num)).coef_mul (D.isO_Sd 0 0) (d := -32) (by norm_num)
  have h2 := (p01.coef_mul (isO_ps (k := k) 1 1) (d := -149) (by norm_num)).coef_mul
    (D.isO_Sd' (a := 0) (b := 1) (Or.inr rfl)) (d := -32) (by norm_num)
  have h3 := ((isO_ps (k := k) 1 1).coef_mul p01 (d := -149) (by norm_num)).coef_mul
    (D.isO_Sd' (a := 1) (b := 0) (Or.inl rfl)) (d := -32) (by norm_num)
  have q := ((((isO_psii_sub (k := k) 1 1).congr' (G := fun C => C.psii 1 1 - 1) fun C => by
    rw [ite_eq_left rfl, map_one]).ofReal (𝕜 := ℂ)).f185)
  have h4 := ((q.coef_mul (isO_ps (k := k) 1 1) (d := -149) (by norm_num)).add (q.up (by norm_num))).coef_mul
    (D.isO_Sd' (a := 1) (b := 1) (Or.inl rfl)) (d := -32) (by norm_num)
  refine (((h1.add h2).add h3).add h4).congr' fun C => ?_
  have e : (ofReal (C.psii 1 1 - 1) : Prof) = rc (C.psii 1 1) - 1 := by rw [map_sub, map_one]
  rw [Hs, e]; ring

end LayerData

end MHD
