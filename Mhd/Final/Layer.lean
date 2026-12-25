/-
Section 9.1 of the paper: the new layer (9.1), as a function of the profiles.
-/
import Mhd.Final.Cuts

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- The data provided by Propositions 6.6 and 8.7. -/
structure LayerData (k : ℕ) where
  A0 : Fam k 4 ℂ
  A : Fam k 4 ℂ
  Z : Fam k 4 ℂ
  I : Finset (ℕ × ℤ)
  Aw : Config k → Fm
  Zw : Config k → Fm
  val : ∀ C : Config k, ∀ t x y θ : ℝ, C.tB ≤ t → |θ| < C.L - 1 →
    A0 C ![t, x, y, θ + 2 * C.L] = ((chi1 ![t, x, y, θ] * phi0 θ : ℝ) : ℂ)
  h1 : Stage1 (R₁ k) A0 A Z
  h2 : Stage2 (R₁ k + 144) A Z I Aw Zw

theorem exists_layerData (k : ℕ) : Nonempty (LayerData k) := by
  obtain ⟨A0, h0, h⟩ := exists_stage1 (k := k)
  obtain ⟨A, Z, h1⟩ := h (R₁ k)
  obtain ⟨I, Aw, Zw, h2⟩ := exists_stage2 h1 (R₁ k + 144)
  exact ⟨⟨A0, A, Z, I, Aw, Zw, fun C t x y θ ht hθ => (h0 C t x y θ ht hθ).1, h1, h2⟩⟩

namespace LayerData

variable (D : LayerData k) (C : Config k)

/-- The family of the vorticities, with the base flow. -/
def Zt : Fm := io (D.Z C) + D.Zw C
/-- The family of the potentials, with the base flow. -/
def At : Fm := io (D.A C) + D.Aw C

/-- The stream function `Φ` of the layer. -/
def Phi : Prof := rc (lift 0 C.etb) * C.Bo (D.Z C) + C.Ev C.wP (C.BF (D.Zw C))
/-- The potential `𝐀` of the layer. -/
def AA : Prof := rc (lift 0 C.etb) * D.A C + C.Aext C.sigma + C.Ev C.wP (D.Aw C)
/-- The fast error `E`, (9.3). -/
def Er : Prof := rc (lift 0 C.etb) * C.Ef (D.Z C) + C.Ev C.wP (C.ElF (D.Zw C))

end LayerData

/-! ### The equations for the profiles -/

namespace Config

variable (C : Config k)

/-- The function `𝐅` in (5.3). -/
def FFp (Φ A : Prof) : Prof := C.tr (C.lp Φ) + const ((C.Γ : ℝ) : ℂ) * C.brk Φ (C.lp Φ) -
  const ((C.Γ : ℝ) : ℂ) * C.brk A (C.lp A)
/-- The function `𝐆` in (5.3). -/
def GGp (Φ A : Prof) : Prof := C.tr A + const ((C.Γ : ℝ) : ℂ) * C.brk Φ A

variable {C}

theorem ev_pd {F G : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (i : Fin 4) : ⇑(pd i F) =ᶠ[𝓝 p] ⇑(pd i G) :=
  D_congr_of_eventuallyEq h _
theorem ev_mul {F G F' G' : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (h' : ⇑F' =ᶠ[𝓝 p] ⇑G') :
    ⇑(F * F') =ᶠ[𝓝 p] ⇑(G * G') := by
  filter_upwards [h, h'] with q a b
  rw [coe_mul, coe_mul, Pi.mul_apply, Pi.mul_apply, a, b]
theorem ev_add {F G F' G' : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (h' : ⇑F' =ᶠ[𝓝 p] ⇑G') :
    ⇑(F + F') =ᶠ[𝓝 p] ⇑(G + G') := by
  filter_upwards [h, h'] with q a b
  rw [coe_add, coe_add, Pi.add_apply, Pi.add_apply, a, b]
theorem ev_sub {F G F' G' : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (h' : ⇑F' =ᶠ[𝓝 p] ⇑G') :
    ⇑(F - F') =ᶠ[𝓝 p] ⇑(G - G') := by
  filter_upwards [h, h'] with q a b
  rw [coe_sub, coe_sub, Pi.sub_apply, Pi.sub_apply, a, b]
theorem ev_dd {F G : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (c : Fin 2) : ⇑(C.dd c F) =ᶠ[𝓝 p] ⇑(C.dd c G) := by
  rw [dd_eq, dd_eq]
  exact ev_add (ev_mul .rfl (ev_pd h _)) (ev_mul .rfl (ev_pd h _))
theorem ev_lp {F G : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) : ⇑(C.lp F) =ᶠ[𝓝 p] ⇑(C.lp G) := by
  rw [lp_eq, lp_eq]
  exact ev_add (ev_add (ev_mul .rfl (ev_dd (ev_dd h _) _)) (ev_mul .rfl (ev_dd (ev_dd h _) _)))
    (ev_mul .rfl (ev_dd (ev_dd h _) _))
theorem ev_tr {F G : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) : ⇑(C.tr F) =ᶠ[𝓝 p] ⇑(C.tr G) := by
  rw [tr_eq, tr_eq]
  exact ev_add (ev_add (ev_add (ev_pd h _) (ev_mul .rfl (ev_pd h _))) (ev_mul .rfl (ev_pd h _)))
    (ev_mul .rfl (ev_pd h _))
theorem ev_brk {F G F' G' : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (h' : ⇑F' =ᶠ[𝓝 p] ⇑G') :
    ⇑(C.brk F F') =ᶠ[𝓝 p] ⇑(C.brk G G') := by
  rw [brk_eq, brk_eq]
  exact ev_sub (ev_mul (ev_dd h _) (ev_dd h' _)) (ev_mul (ev_dd h _) (ev_dd h' _))
theorem ev_FFp {F G F' G' : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (h' : ⇑F' =ᶠ[𝓝 p] ⇑G') :
    ⇑(C.FFp F F') =ᶠ[𝓝 p] ⇑(C.FFp G G') :=
  ev_sub (ev_add (ev_tr (ev_lp h)) (ev_mul .rfl (ev_brk h (ev_lp h)))) (ev_mul .rfl (ev_brk h' (ev_lp h')))
theorem ev_GGp {F G F' G' : Prof} {p : Pt 4} (h : ⇑F =ᶠ[𝓝 p] ⇑G) (h' : ⇑F' =ᶠ[𝓝 p] ⇑G') :
    ⇑(C.GGp F F') =ᶠ[𝓝 p] ⇑(C.GGp G G') := ev_add (ev_tr h') (ev_mul .rfl (ev_brk h h'))

end Config

namespace LayerData

variable (D : LayerData k) {C : Config k}

theorem hb (D : LayerData k) : WX {0} (fun _ => 0) (fun C => io (D.A C)) (fun C => io (D.Z C)) := baseWX D.h1

/-- The families of the layer are in the class `𝖷`, with exponents `≤ 0`. -/
theorem wx_t (D : LayerData k) : WX (insert 0 D.I) (fun _ => 0) (fun C => D.At C) (fun C => D.Zt C) := by
  have h0 : (({0} : Finset (ℕ × ℤ))) ⊆ insert 0 D.I := by
    intro i hi; exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 hi))
  refine (D.hb.mono h0 fun _ => le_rfl).add (D.h2.cl.mono (Finset.subset_insert _ _) fun i => ?_)
  have := ea_mem i.1
  rw [exX]; linarith

theorem BF_Zt : C.BF (D.Zt C) = io (C.Bo (D.Z C)) + C.BF (D.Zw C) := by
  rw [Zt, Config.BF_add (R := 1) (D.hb.zZ C) (D.h2.cl.zZ C), Config.BF_io]

theorem LF_BF_Zt : C.LF (C.BF (D.Zt C)) = D.Zt C + C.ElF (D.Zt C) + C.EsF (D.Zt C) :=
  Config.LF_BF (D.wx_t.perZ C)

end LayerData

/-! ### The time intervals -/

theorem Config.Λ_big (C : Config k) : 8 * C.L ≤ C.Λ := by
  have h1 := C.L20_le_Λ
  have h2 := C.hL
  have h3 : (2 : ℝ) ^ 19 ≤ C.L ^ 19 := pow_le_pow_left₀ (by norm_num) h2 19
  calc 8 * C.L ≤ C.L ^ 19 * C.L := by
        have := C.L_pos
        gcongr
        exact le_trans (by norm_num) h3
    _ = C.L ^ 20 := by ring
    _ ≤ _ := h1

/-- The layer is completely switched on before the first pulse. -/
theorem Config.on_lt (C : Config k) : C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹ < C.τ 1 - C.Λ⁻¹ := by
  have hN := C.N_pos
  have h1 := C.gap_τ (i := 0) (j := 1) (by omega) (by omega)
  have h2 := C.Λ_big
  have hL := C.L_pos
  have h3 : C.Λ⁻¹ ≤ (8 * C.L)⁻¹ := inv_anti₀ (by positivity) h2
  have h4 : 1 / C.L = 1 / (2 * C.L) + 4 * (8 * C.L)⁻¹ := by field_simp; norm_num
  have h5 : 0 < (8 * C.L)⁻¹ := by positivity
  linarith

theorem Config.τ1_le_tB (C : Config k) : C.τ 1 ≤ C.tB := C.τ_mono (by have := C.N_pos; omega) le_rfl

theorem Config.sigma_before {C : Config k} {t : ℝ} (h : t < C.τ 1 - C.Λ⁻¹) : C.sigma t = 0 := by
  rw [Config.sigma, SF.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨h1, h2⟩ := C.mem_ixs.1 hj
  refine itd_d1_sj_zero (n := 0) fun hs => ?_
  have := C.τ_mono h1 h2
  linarith [hs.1]

theorem Aext_zero {C : Config k} {p : Pt 4} {U : Set ℝ} (hU : IsOpen U) (hp : p 0 ∈ U)
    (h : ∀ t ∈ U, C.sigma t = 0) : ⇑(C.Aext C.sigma) =ᶠ[𝓝 p] ⇑(0 : Prof) := by
  filter_upwards [(hU.preimage (continuous_apply 0)).mem_nhds hp] with q hq
  have h1 : C.sigma (q 0) = 0 := h _ hq
  change -(_ * ((C.sigma (q 0) : ℝ) : ℂ) * _) = (0 : ℂ)
  rw [h1]; simp

/-- The waves vanish where their amplitude does. -/
theorem Ev_zero_near {C : Config k} {I : Finset (ℕ × ℤ)} {X : Fm} (h : Fm.Sup I X) (hI : ∀ i ∈ I, PJ i)
    {p : Pt 4} (hp : p 0 < C.tB + (C.pw 182)⁻¹) : ⇑(C.Ev C.wP X) =ᶠ[𝓝 p] ⇑(0 : Prof) := by
  filter_upwards [C.wP_zero hp] with q hq
  rw [Config.Ev_eq h, SF.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 := (hI i hi).1
  change X.co i q * (C.wP q ^ i.1 * C.Eph i.2 q) = 0
  rw [hq]
  change _ * ((0 : ℂ) ^ i.1 * _) = 0
  rw [zero_pow (by omega)]; ring

theorem etb_near {C : Config k} {p : Pt 4} (h : C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹ < p 0) :
    ⇑(rc (lift 0 C.etb) : Prof) =ᶠ[𝓝 p] ⇑(1 : Prof) := by
  have ho : IsOpen {q : Pt 4 | C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹ < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  filter_upwards [ho.mem_nhds h] with q hq
  change ((C.etb (q 0) : ℝ) : ℂ) = 1
  rw [C.etb_one (le_of_lt hq), Complex.ofReal_one]

namespace Config

variable {C : Config k}

theorem El_add (ℓ : ℤ) (F G : Prof) : C.El ℓ (F + G) = C.El ℓ F + C.El ℓ G := by
  rw [El, El, El]
  split_ifs
  · rw [Ef, Xi_add, lr_add]; rfl
  · rw [Xl_add, lrl_add]

theorem ElF_add (X Y : Fm) : C.ElF (X + Y) = C.ElF X + C.ElF Y := ext_co fun i => by
  rw [Fm.co_add, co_ElF, co_ElF, co_ElF, Fm.co_add, El_add]

theorem ElF_io (F : Prof) : C.ElF (io F) = io (C.Ef F) := by
  rw [ElF, cmap_io]; congr 1

end Config

namespace LayerData

variable (D : LayerData k) {C : Config k}

theorem Ev_zero_BF {p : Pt 4} (hp : p 0 < C.tB + (C.pw 182)⁻¹) :
    ⇑(C.Ev C.wP (C.BF (D.Zw C))) =ᶠ[𝓝 p] ⇑(0 : Prof) :=
  Ev_zero_near (Config.Sup_BF (D.h2.cl.supZ C)) D.h2.pj hp
theorem Ev_zero_A {p : Pt 4} (hp : p 0 < C.tB + (C.pw 182)⁻¹) :
    ⇑(C.Ev C.wP (D.Aw C)) =ᶠ[𝓝 p] ⇑(0 : Prof) := Ev_zero_near (D.h2.cl.supA C) D.h2.pj hp
theorem Ev_zero_El {p : Pt 4} (hp : p 0 < C.tB + (C.pw 182)⁻¹) :
    ⇑(C.Ev C.wP (C.ElF (D.Zw C))) =ᶠ[𝓝 p] ⇑(0 : Prof) :=
  Ev_zero_near ((D.h2.cl.supZ C).cmap _) D.h2.pj hp

/-- Before the pulses. -/
theorem near_a {p : Pt 4} (h : p 0 < C.τ 1 - C.Λ⁻¹) :
    ⇑(D.Phi C) =ᶠ[𝓝 p] ⇑(rc (lift 0 C.etb) * C.Bo (D.Z C)) ∧
      ⇑(D.AA C) =ᶠ[𝓝 p] ⇑(rc (lift 0 C.etb) * D.A C) ∧
      ⇑(D.Er C) =ᶠ[𝓝 p] ⇑(rc (lift 0 C.etb) * C.Ef (D.Z C)) := by
  have hp : p 0 < C.tB + (C.pw 182)⁻¹ := by
    have := inv_pos.2 (C.pw_pos 182)
    linarith [C.Λinv_pos, C.τ1_le_tB]
  have hA := Aext_zero (C := C) isOpen_Iio h fun t ht => Config.sigma_before ht
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [D.Ev_zero_BF hp] with q a
    rw [Phi, coe_add, Pi.add_apply, a]; exact add_zero _
  · filter_upwards [D.Ev_zero_A hp, hA] with q a b
    rw [AA, coe_add, Pi.add_apply, a, coe_add, Pi.add_apply, b]
    change _ + (0 : ℂ) + (0 : ℂ) = _
    rw [add_zero, add_zero]
  · filter_upwards [D.Ev_zero_El hp] with q a
    rw [Er, coe_add, Pi.add_apply, a]; exact add_zero _

/-- During the pulses. -/
theorem near_b {p : Pt 4} (h : C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹ < p 0) (hp : p 0 < C.tB + (C.pw 182)⁻¹) :
    ⇑(D.Phi C) =ᶠ[𝓝 p] ⇑(C.Bo (D.Z C)) ∧ ⇑(D.AA C) =ᶠ[𝓝 p] ⇑(D.A C + C.Aext C.sigma) ∧
      ⇑(D.Er C) =ᶠ[𝓝 p] ⇑(C.Ef (D.Z C)) := by
  have h1 := etb_near h
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [D.Ev_zero_BF hp, h1] with q a b
    rw [Phi, coe_add, Pi.add_apply, a, coe_mul, Pi.mul_apply, b]
    change 1 * _ + (0 : ℂ) = _
    rw [one_mul, add_zero]
  · filter_upwards [D.Ev_zero_A hp, h1] with q a b
    rw [AA, coe_add, Pi.add_apply, a, coe_add, Pi.add_apply, coe_mul, Pi.mul_apply, b, coe_add, Pi.add_apply]
    change 1 * _ + _ + (0 : ℂ) = _
    rw [one_mul, add_zero]
  · filter_upwards [D.Ev_zero_El hp, h1] with q a b
    rw [Er, coe_add, Pi.add_apply, a, coe_mul, Pi.mul_apply, b]
    change 1 * _ + (0 : ℂ) = _
    rw [one_mul, add_zero]

theorem ElF_Zt : C.ElF (D.Zt C) = io (C.Ef (D.Z C)) + C.ElF (D.Zw C) := by
  rw [Zt, Config.ElF_add, Config.ElF_io]

/-- After the collision. -/
theorem near_2 {p : Pt 4} (h : C.tB < p 0) :
    ⇑(D.Phi C) =ᶠ[𝓝 p] ⇑(C.Ev C.wP (C.BF (D.Zt C))) ∧ ⇑(D.AA C) =ᶠ[𝓝 p] ⇑(C.Ev C.wP (D.At C)) ∧
      ⇑(D.Er C) =ᶠ[𝓝 p] ⇑(C.Ev C.wP (C.ElF (D.Zt C))) := by
  have h1 := etb_near (C := C) (p := p) (by linarith [C.on_lt, C.τ1_le_tB, C.Λinv_pos])
  have hA := Aext_zero (C := C) isOpen_Ioi h fun t ht => (Config.sig_last ht).1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with q b
    rw [Phi, BF_Zt, map_add, Config.Ev_io, coe_add, Pi.add_apply, coe_mul, Pi.mul_apply, b, coe_add, Pi.add_apply]
    change 1 * _ + _ = _
    rw [one_mul]
  · filter_upwards [hA, h1] with q a b
    rw [AA, At, map_add, Config.Ev_io, coe_add, Pi.add_apply, coe_add, Pi.add_apply, a, coe_mul, Pi.mul_apply, b,
      coe_add, Pi.add_apply]
    change 1 * _ + (0 : ℂ) + _ = _
    rw [one_mul, add_zero]
  · filter_upwards [h1] with q b
    rw [Er, ElF_Zt, map_add, Config.Ev_io, coe_add, Pi.add_apply, coe_mul, Pi.mul_apply, b, coe_add, Pi.add_apply]
    change 1 * _ + _ = _
    rw [one_mul]

end LayerData

/-! ### The residual of the whole family -/

theorem half_two (X : Fm) : io (const ((1 / 2 : ℝ) : ℂ)) * (X + X) = X := by
  have e : io (const ((1 / 2 : ℝ) : ℂ)) + io (const ((1 / 2 : ℝ) : ℂ)) = (1 : Fm) := by
    rw [← map_add, ← map_add, ← Complex.ofReal_add]
    norm_num
  rw [mul_add, ← add_mul, e, one_mul]

section Residual

variable {C : Config k} (A Z : Prof) (Aw Zw : Fm)

theorem io_brk (F K : Prof) : C.BrF (io F) (io K) = io (C.brk F K) := by
  rw [Config.BrF_eq, Config.Dd_io, Config.Dd_io, Config.Dd_io, Config.Dd_io, Config.brk_eq, map_sub, map_mul, map_mul]

/-- The residual of the potential. -/
theorem resA_eq (hz : SupZ 1 Z) (hw : ∀ i, SupZ 1 (Zw.co i)) :
    C.Tr (io A + Aw) + io (const ((C.Γ : ℝ) : ℂ)) * C.BrF (C.BF (io Z + Zw)) (io A + Aw) =
      io (C.tr A + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo Z) A) + RwA C A Z Aw Zw := by
  have z0 : ∀ i, SupZ 1 ((io Z).co i) := fun i => by rw [co_io]; split_ifs; exacts [hz, SupZ.zero]
  have h2 := half_two (io (const ((C.Γ : ℝ) : ℂ)) * C.BrF (C.BF Zw) Aw)
  have e : io (const ((1 / 2 : ℝ) : ℂ)) * C.SQA Aw Zw Aw Zw = io (const ((C.Γ : ℝ) : ℂ)) * C.BrF (C.BF Zw) Aw := by
    conv_rhs => rw [← h2]
    rw [Config.SQA]; ring
  rw [RwA, linA, e, Config.SQA, Config.BF_add z0 hw, Config.BF_io, map_add, Config.Tr_io, Config.BrF_add_left,
    Config.BrF_add_right, Config.BrF_add_right, io_brk, map_add io, map_mul io]
  ring

/-- The residual of the vorticity. -/
theorem resZ_eq (hz : SupZ 1 Z) (hw : ∀ i, SupZ 1 (Zw.co i)) :
    C.Tr (io Z + Zw) + io (const ((C.Γ : ℝ) : ℂ)) * (C.BrF (C.BF (io Z + Zw)) (io Z + Zw) -
        C.BrF (io A + Aw) (C.LF (io A + Aw))) =
      io (C.tr Z + const ((C.Γ : ℝ) : ℂ) * (C.brk (C.Bo Z) Z - C.brk A (C.lp A))) + RwZ C A Z Aw Zw := by
  have z0 : ∀ i, SupZ 1 ((io Z).co i) := fun i => by rw [co_io]; split_ifs; exacts [hz, SupZ.zero]
  have h2 := half_two (io (const ((C.Γ : ℝ) : ℂ)) * (C.BrF (C.BF Zw) Zw - C.BrF Aw (C.LF Aw)))
  have e : io (const ((1 / 2 : ℝ) : ℂ)) * C.SQZ Aw Zw Aw Zw =
      io (const ((C.Γ : ℝ) : ℂ)) * (C.BrF (C.BF Zw) Zw - C.BrF Aw (C.LF Aw)) := by
    conv_rhs => rw [← h2]
    rw [Config.SQZ]; ring
  rw [RwZ, linZ, e, Config.SQZ, Config.BF_add z0 hw, Config.BF_io, map_add, Config.Tr_io, Config.LF_add,
    Config.LF_io, Config.BrF_add_left, Config.BrF_add_right, Config.BrF_add_right, Config.BrF_add_left,
    Config.BrF_add_right, Config.BrF_add_right, io_brk, io_brk, map_add io, map_mul io, map_sub io]
  ring

end Residual

namespace LayerData

variable (D : LayerData k) (C : Config k)

/-- The equation of the potential after the collision. -/
theorem GGp_2 : C.GGp (C.Ev C.wP (C.BF (D.Zt C))) (C.Ev C.wP (D.At C)) =
    C.Ev C.wP (io (C.tr (D.A C) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo (D.Z C)) (D.A C)) +
      RwA C (D.A C) (D.Z C) (D.Aw C) (D.Zw C)) + rc (lift 0 C.wD) * C.EvD C.wP (D.At C) := by
  rw [← resA_eq (D.A C) (D.Z C) (D.Aw C) (D.Zw C) (D.h1.inX.supZ C) (D.h2.cl.zZ C), Config.GGp,
    Config.Ev_Tr C.tr_wP, ← Config.Ev_BrF C.dd_wP, map_add, map_mul, Config.Ev_io]
  simp only [At, Zt]
  ring

/-- The equation of the vorticity after the collision. -/
theorem FFp_2 : C.FFp (C.Ev C.wP (C.BF (D.Zt C))) (C.Ev C.wP (D.At C)) =
    C.Ev C.wP (io (C.tr (D.Z C) + const ((C.Γ : ℝ) : ℂ) * (C.brk (C.Bo (D.Z C)) (D.Z C) -
        C.brk (D.A C) (C.lp (D.A C)))) + RwZ C (D.A C) (D.Z C) (D.Aw C) (D.Zw C)) +
      rc (lift 0 C.wD) * C.EvD C.wP (D.Zt C) +
      (C.Ev C.wP (C.Tr (C.ElF (D.Zt C)) + io (const ((C.Γ : ℝ) : ℂ)) * C.BrF (C.BF (D.Zt C)) (C.ElF (D.Zt C))) +
        rc (lift 0 C.wD) * C.EvD C.wP (C.ElF (D.Zt C))) +
      (C.Ev C.wP (C.Tr (C.EsF (D.Zt C)) + io (const ((C.Γ : ℝ) : ℂ)) * C.BrF (C.BF (D.Zt C)) (C.EsF (D.Zt C))) +
        rc (lift 0 C.wD) * C.EvD C.wP (C.EsF (D.Zt C))) := by
  rw [← resZ_eq (D.A C) (D.Z C) (D.Aw C) (D.Zw C) (D.h1.inX.supZ C) (D.h2.cl.zZ C), Config.FFp,
    ← Config.Ev_LF C.dd_wP, ← Config.Ev_LF C.dd_wP, D.LF_BF_Zt, ← Config.Ev_BrF C.dd_wP, ← Config.Ev_BrF C.dd_wP,
    Config.BrF_add_right, Config.BrF_add_right]
  have t1 := Config.Ev_Tr (C := C) C.tr_wP (D.Zt C)
  have t2 := Config.Ev_Tr (C := C) C.tr_wP (C.ElF (D.Zt C))
  have t3 := Config.Ev_Tr (C := C) C.tr_wP (C.EsF (D.Zt C))
  have e : C.Ev C.wP (io (const ((C.Γ : ℝ) : ℂ))) = const ((C.Γ : ℝ) : ℂ) := Config.Ev_io _ _
  simp only [map_add, map_sub, map_mul, e, t1, t2, t3]
  simp only [At, Zt, map_add]
  ring

end LayerData

end MHD
