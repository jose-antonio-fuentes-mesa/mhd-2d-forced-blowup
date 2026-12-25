/-
Section 9.5 of the paper: the property (a), the forces of the new layer, and the supports.
-/
import Mhd.Final.Size

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### The radius of the mollifier -/

/-- The radius `R₂ε/2` of the mollifier. -/
def radM (C : Config k) : ℝ := R₂ k * (epsM (qq k) C / 2)

theorem radM_nonneg (C : Config k) : 0 ≤ radM C := by
  have := epsM_pos (qq k) C
  rw [radM]; positivity

/-- The radius of the mollifier is much smaller than `λ⁻¹`. -/
theorem ev_radM : ∀ᶠ C : Config k in ev k, radM C ≤ (C.Λ ^ qq k)⁻¹ / 2 ∧ radM C ≤ C.Λ⁻¹ ∧ radM C ≤ 1 / (4 * C.gr) := by
  filter_upwards [ev_const_le_Λ (k := k) (R₂ k), ev_gr_le (k := k)] with C h h2
  have hΛ := C.Λ_pos
  have hq := pow_pos hΛ (qq k)
  have h1 : radM C ≤ (C.Λ ^ qq k)⁻¹ / 2 := by
    have e : radM C = (C.Λ ^ qq k)⁻¹ / 2 * (R₂ k / C.Λ) := by rw [radM, epsM]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hΛ).2 h)
  have h3 : C.Λ ≤ C.Λ ^ qq k := le_self_pow₀ C.one_le_Λ (by have := qq_ge k; omega)
  have h4 : (C.Λ ^ qq k)⁻¹ ≤ C.Λ⁻¹ := inv_anti₀ hΛ h3
  have h5 : 0 < (C.Λ ^ qq k)⁻¹ := inv_pos.2 hq
  refine ⟨h1, by linarith, ?_⟩
  have hg := C.gr_pos
  have h6 : C.pw 185 ≤ C.Λ ^ qq k := by rw [C.pw_eq]; exact pow_le_pow_right₀ C.one_le_Λ le_qq
  have h7 : (C.Λ ^ qq k)⁻¹ ≤ 1 / (4 * C.gr) := by
    rw [one_div]; exact inv_anti₀ (by positivity) (h2.trans h6)
  linarith

theorem small_num (C : Config k) : 6 * C.L / C.Λ ≤ 1 / (16 * C.L) ∧ C.Λ⁻¹ ≤ 1 / (16 * C.L) := by
  have hL := C.L_pos
  have hΛ := C.Λ_pos
  have h3 : 96 * C.L ^ 2 ≤ C.Λ := by
    have h4 := C.L20_le_Λ
    have h5 : (2 : ℝ) ^ 18 ≤ C.L ^ 18 := pow_le_pow_left₀ (by norm_num) C.hL 18
    calc 96 * C.L ^ 2 ≤ C.L ^ 18 * C.L ^ 2 := by gcongr; exact le_trans (by norm_num) h5
      _ = C.L ^ 20 := by ring
      _ ≤ _ := h4
  constructor
  · rw [div_le_div_iff₀ hΛ (by positivity)]; nlinarith
  · rw [inv_eq_one_div, div_le_div_iff₀ hΛ (by positivity)]
    nlinarith [C.hL]

/-! ### Supports of the new layer -/

namespace LayerData

variable (D : LayerData k)

theorem Gf_ne {C : Config k} {p : Pt 3} (h : D.Gf C p ≠ 0) : tOn C < p 0 ∧ ∀ i : Fin 2, |p (xi i)| ≤ 6 * C.L / C.Λ := by
  have h1 : D.phi2 C p ≠ 0 := fun h' => h (by
    change etf3 C p * D.phi2 C p = 0
    rw [h', mul_zero])
  exact ⟨by_contra fun h' => h1 (D.st_phi2 C p (not_lt.1 h')), fun i => (D.sz_phi2 C).x_le h1 i⟩

theorem psif_ne {C : Config k} {p : Pt 3} (h : D.psif C p ≠ 0) : tOn C < p 0 ∧ ∀ i : Fin 2, |p (xi i)| ≤ 6 * C.L / C.Λ := by
  have h1 : D.psi1 C p ≠ 0 := fun h' => h (by
    change etf3 C p * D.psi1 C p = 0
    rw [h', mul_zero])
  exact ⟨by_contra fun h' => h1 (D.st_psi1 C p (not_lt.1 h')), fun i => (D.sz_psi1 C).x_le h1 i⟩

/-- The support of the mollified stream function. -/
theorem phif_ne {C : Config k} {p : Pt 3} (h : D.phif C p ≠ 0) :
    tOn C - radM C < p 0 ∧ ∀ i : Fin 2, |p (xi i)| ≤ 6 * C.L / C.Λ + radM C := by
  have hR : 1 ≤ R₂ k := by rw [R₂_eq]; have := qq_ge k; nlinarith
  have h1 : ∃ q : Pt 3, (∀ i, |q i - p i| ≤ radM C) ∧ D.Gf C q ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (Mol_local (epsM_pos (qq k) C) hR fun q hq => h' q hq)
  obtain ⟨q, hq, h2⟩ := h1
  obtain ⟨h3, h4⟩ := D.Gf_ne h2
  refine ⟨?_, fun i => ?_⟩
  · have := (abs_le.1 (hq 0)).2
    linarith
  · have h5 := hq (xi i)
    calc |p (xi i)| = |q (xi i) - (q (xi i) - p (xi i))| := by rw [sub_sub_cancel]
      _ ≤ |q (xi i)| + |q (xi i) - p (xi i)| := abs_sub _ _
      _ ≤ _ := add_le_add (h4 i) h5

/-- The set that contains the supports of the new layer. -/
def Ks (C : Config k) : Set (Pt 3) := {p | C.τ 0 ≤ p 0 ∧ |p 1| ≤ 1 / (8 * C.L) ∧ |p 2| ≤ 1 / (8 * C.L)}

theorem isClosed_Ks (C : Config k) : IsClosed (Ks C) :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le (continuous_apply 1).abs continuous_const).inter
      (isClosed_le (continuous_apply 2).abs continuous_const))

/-- The supports of the new layer. -/
theorem supp_layer : ∀ᶠ C in ev k, (∀ p, D.phif C p ≠ 0 → p ∈ Ks C) ∧ ∀ p, D.psif C p ≠ 0 → p ∈ Ks C := by
  filter_upwards [ev_radM (k := k)] with C hr
  obtain ⟨s1, s2⟩ := small_num C
  have hL := C.L_pos
  have e : 1 / (8 * C.L) = 1 / (16 * C.L) + 1 / (16 * C.L) := by field_simp; norm_num
  have e2 : tOn C = C.τ 0 + 1 / (2 * C.L) := rfl
  have e3 : 1 / (2 * C.L) = 8 * (1 / (16 * C.L)) := by field_simp; norm_num
  have h16 : 0 < 1 / (16 * C.L) := by positivity
  constructor
  · intro p hp
    obtain ⟨h1, h2⟩ := D.phif_ne hp
    have a1 := h2 0
    have a2 := h2 1
    change |p 1| ≤ _ at a1
    change |p 2| ≤ _ at a2
    exact ⟨by linarith [hr.2.1], by linarith [hr.2.1], by linarith [hr.2.1]⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := D.psif_ne hp
    have a1 := h2 0
    have a2 := h2 1
    change |p 1| ≤ _ at a1
    change |p 2| ≤ _ at a2
    exact ⟨by linarith, by linarith, by linarith⟩

end LayerData

/-! ### The classes in the core of the pump -/

/-- The times before the switching off of the layer. -/
def Jf : Config k → Set ℝ := fun C => Ico (C.τ 0) (C.tf - 1 / (2 * C.gr))

/-- The region of the forces: the core of the pump. -/
def frB (c : ℕ) : Frame k 3 where
  R C := {p | p 0 ∈ Jf C ∧ |p 1| < 1 / (2 * C.L) ∧ |p 2| < 1 / (2 * C.L)}
  cost C _ := C.Λ ^ c
  cost_pos C _ := pow_pos C.Λ_pos c

section FrB

variable {c : ℕ} {a b : ℤ} {F G : Fam k 3 ℂ}

theorem Jf_sub (C : Config k) : Jf C ⊆ J0 C := fun t ht => ⟨ht.1, ht.2.trans (by
  have := C.gr_pos
  have : 0 < 1 / (2 * C.gr) := by positivity
  linarith)⟩

theorem IsO.pdB (h : IsO (frB c) F (Wt a one1)) (i : Fin 3) :
    IsO (frB c) (fun C => SF.pd i (F C)) (Wt (a + c) one1) :=
  (h.pd i).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
    change C.Λ ^ c * Wt a one1 C p = _
    rw [Wt_one, Wt_one, Λz_add, zpow_natCast]; ring)))

theorem IsO.toB (h : IsO (fr3 J0 c) F (Wt a one1)) (hz : ∀ C, Sz C (F C)) : IsO (frB c) F (Wt a one1) := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C h1 p hp
  by_cases hz' : |C.gz 0 p| < 4 ∧ |C.gz 1 p| < 4
  · exact h1 p ⟨Jf_sub C hp.1, hz'⟩
  · rw [not_and_or, not_lt, not_lt] at hz'
    rw [(pdw_congr_of_eventuallyEq ((hz C).near hz') w).eq_of_nhds, pdw_zero]
    change ‖(0 : ℂ)‖ ≤ _
    have h2 := (wcost_pos ((frB (k := k) c).cost_pos C) w).le
    have h3 := (pow_pos C.L_pos N).le
    have h4 := (Λz_pos C a).le
    rw [norm_zero, Wt_one]; positivity

theorem IsO.UtoB (h : IsO (frU c) F (Wt a one1)) : IsO (frB c) F (Wt a one1) :=
  h.mono_frame (Eventually.of_forall fun _ _ _ => mem_univ _) (Eventually.of_forall fun _ _ => le_rfl)

theorem wcostB (C : Config k) (c : ℕ) (w : List (Fin 3)) : wcost ((frB c).cost C) w = (C.Λ ^ c) ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [wcost_cons, ih, List.length_cons, pow_succ, mul_comm]; rfl

/-- The region is in the interior of the core of the pump. -/
theorem frB_core {C : Config k} (hJ : J1 C ⊆ C.Ia) {p : Pt 3} (hp : p ∈ (frB c).R C) : p ∈ CoreP C := by
  have h0 := Jf_sub C hp.1
  have hL := C.L_pos
  refine ⟨hJ ⟨h0.1, h0.2.trans_le C.tf_lt_tb⟩, ?_⟩
  have e : (1 / C.L) ^ 2 = 4 * (1 / (2 * C.L)) ^ 2 := by field_simp; norm_num
  have h4 := sq_lt_sq' (abs_lt.1 hp.2.1).1 (abs_lt.1 hp.2.1).2
  have h5 := sq_lt_sq' (abs_lt.1 hp.2.2).1 (abs_lt.1 hp.2.2).2
  have h6 : 0 < (1 / (2 * C.L)) ^ 2 := by positivity
  rw [e]; linarith

/-- (B2): the derivatives of the old stream function are `O(1)`. -/
theorem isO_dphi {i : Fin 3} (hi : i ≠ 0) : IsO (frB c) (fun C : Config k => pd i (ofReal C.φ : SF3 ℂ)) (Wt 0 one1) := by
  intro w
  refine ⟨2 * (w.length + 1), ?_⟩
  filter_upwards [ev_m (k := k) fun _ _ => w.length + 1, ev_J1_sub (k := k)] with C hm hJ p hp
  have hc := frB_core hJ hp
  have h1 := C.pump.bounds (w ++ [i]) (by simpa using hm) ⟨i, by simp, hi⟩ p (C.Ia_sub hc.1) hc.2.le
  have e : pdw w (pd i (ofReal C.φ : SF3 ℂ)) = ofReal (pdw (w ++ [i]) C.φ) := by
    rw [← pdw_ofReal, pdw_append]; rfl
  have h2 : 1 ≤ (C.Λ ^ c) ^ w.length := one_le_pow₀ (one_le_pow₀ C.one_le_Λ)
  have hL := pow_pos C.L_pos (2 * (w.length + 1))
  rw [e, wcostB, Wt_one, zpow_zero, mul_one]
  change ‖((pdw (w ++ [i]) C.φ p : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hl : (w ++ [i]).length = w.length + 1 := by simp
  rw [hl] at h1
  exact h1.trans (le_mul_of_one_le_left hL.le h2)

theorem IsO.brB (h : ∀ i : Fin 3, i ≠ 0 → IsO (frB c) (fun C => SF.pd i (F C)) (Wt a one1))
    (h' : ∀ i : Fin 3, i ≠ 0 → IsO (frB c) (fun C => SF.pd i (G C)) (Wt b one1)) {d : ℤ} (hd : a + b ≤ d) :
    IsO (frB c) (fun C => br (F C) (G C)) (Wt d one1) :=
  ((h 1 (by decide)).coef_mul (h' 2 (by decide)) hd).sub ((h 2 (by decide)).coef_mul (h' 1 (by decide)) hd)

theorem IsO.lapB (h : IsO (frB c) F (Wt a one1)) : IsO (frB c) (fun C => lap (F C)) (Wt (a + 2 * c) one1) :=
  (((h.pdB 1).pdB 1).of_eq (by ring)).add (((h.pdB 2).pdB 2).of_eq (by ring))

/-- The derivatives of a function in a class. -/
theorem IsO.boundB {m : ℕ} {e : ℤ} (h : IsO (frB c) F (Wt a one1)) (he : a + c * m ≤ e) :
    ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ m → ∀ p ∈ (frB c).R C, ‖pdw w (F C) p‖ ≤ C.Λ ^ (e + 1) / 4 := by
  refine ev_words fun w hw => ?_
  obtain ⟨N, hN⟩ := h w
  filter_upwards [hN, ev_LN (k := k) N] with C h1 h2 p hp
  refine (h1 p hp).trans ?_
  rw [wcostB, Wt_one, ← pow_mul]
  have hz := Λz_pos C a
  have hL := pow_pos C.L_pos N
  have h3 : C.Λ ^ (c * w.length) ≤ C.Λ ^ (c * m) := pow_le_pow_right₀ C.one_le_Λ (Nat.mul_le_mul_left _ hw)
  have hp3 := pow_pos C.Λ_pos (c * m)
  have hp4 := pow_pos C.Λ_pos (c * w.length)
  have hΛ := C.Λ_pos
  calc C.Λ ^ (c * w.length) * C.L ^ N * C.Λ ^ a ≤ C.Λ ^ (c * m) * (C.Λ / 4) * C.Λ ^ a := by gcongr
    _ = C.Λ ^ (((c * m : ℕ) : ℤ) + a + 1) / 4 := by
        rw [Λz_add, Λz_add, zpow_natCast, zpow_one]; ring
    _ ≤ C.Λ ^ (e + 1) / 4 := by
        have : C.Λ ^ (((c * m : ℕ) : ℤ) + a + 1) ≤ C.Λ ^ (e + 1) := Λz_le C (by push_cast; linarith)
        linarith

end FrB

/-! ### Property (a) -/

namespace LayerData

variable (D : LayerData k)

/-- The difference `𝗏` between the final stream function and `φ̃⁽¹⁾`, before the switching off. -/
def vv (C : Config k) : SF3 ℂ := (D.phif C - D.Gf C) - D.vc C

theorem vv_eq (C : Config k) : (D.phif C - D.Gf C) - D.vc C = D.vv C := rfl

omit D in
theorem vv_gen (c R : ℕ) (P F V : Fam k 3 ℂ) (hP : ∀ C, P C = Mol (epsM c C) R (F C)) (h : IsO (frU c) F (Wt 0 one1))
    (hv : IsO (frB c) V (Wt (-(R : ℤ)) one1)) :
    IsO (frB c) (fun C => (P C - F C) - V C) (Wt (-(R : ℤ)) one1) := by
  have h0 : IsO (frU c) (fun C => P C - F C) (Wt (-(R : ℤ)) one1) :=
    ((h.Mol_sub R).of_eq (zero_sub _)).congr' fun C => by rw [hP C]
  exact h0.UtoB.sub hv

/-- (9.11): `𝗏 = O(Λ^{-R₂})`. -/
theorem isO_vv : IsO (frB (qq k)) (fun C => D.vv C) (Wt (-(R₂ k : ℤ)) one1) :=
  (vv_gen (qq k) (R₂ k) D.phif D.Gf D.vc (fun _ => rfl) D.isO_Gf (D.isO_vc.toB fun C => D.sz_vc C)).congr' D.vv_eq

theorem etf_near {C : Config k} {p : Pt 3} (h : p 0 < C.tf - 1 / (2 * C.gr)) : ⇑(etf3 C) =ᶠ[𝓝 p] ⇑(1 : SF3 ℂ) := by
  have ho : IsOpen {q : Pt 3 | q 0 < C.tf - 1 / (2 * C.gr)} := isOpen_lt (continuous_apply 0) continuous_const
  filter_upwards [ho.mem_nhds h] with q hq
  rw [etf3_apply, C.etf_one (le_of_lt hq), Complex.ofReal_one]; rfl

/-- Before the switching off, `φ̃ = φ̃⁽¹⁾ + 𝗏` and `ψ̃ = ψ̃⁽¹⁾`. -/
theorem before_off {C : Config k} {p : Pt 3} (h : p 0 < C.tf - 1 / (2 * C.gr)) :
    ⇑(D.phif C) =ᶠ[𝓝 p] ⇑(D.phi1 C + D.vv C) ∧ ⇑(D.psif C) =ᶠ[𝓝 p] ⇑(D.psi1 C) := by
  constructor
  · filter_upwards [etf_near h] with q hq
    rw [coe_add, Pi.add_apply, vv, coe_sub, Pi.sub_apply, coe_sub, Pi.sub_apply, Gf, coe_mul, Pi.mul_apply, hq, phi2,
      coe_sub, Pi.sub_apply, coe_one, Pi.one_apply]
    ring
  · filter_upwards [etf_near h] with q hq
    rw [psif, coe_mul, Pi.mul_apply, hq, coe_one, Pi.one_apply, one_mul]

theorem lap_add (a b : SF3 ℂ) : lap (a + b) = lap a + lap b := by simp only [lap, map_add]; ring

/-- The change of the forces due to `𝗏`. -/
theorem FF_add (a v b : SF3 ℂ) : FF (a + v) b - FF a b =
    pd 0 (lap v) + br a (lap v) + br v (lap a) + br v (lap v) := by
  simp only [FF, lap_add, map_add, br]; ring
theorem GG_add (a v b : SF3 ℂ) : GG (a + v) b - GG a b = br v b := by simp only [GG, map_add, br]; ring

theorem isO_phi1B : IsO (frB (qq k)) (fun C => D.phi1 C) (Wt 0 one1) := by
  obtain ⟨q1, -⟩ := ints k
  exact (D.fs_phi1.isO (d := 0) (by linarith) (by linarith)).toB fun C => D.sz_phi1 C
theorem isO_psi1B : IsO (frB (qq k)) (fun C => D.psi1 C) (Wt 0 one1) := by
  obtain ⟨q1, -⟩ := ints k
  exact (D.fs_psi1.isO (d := 0) (by linarith) (by linarith)).toB fun C => D.sz_psi1 C

/-- The forces due to `𝗏`. -/
theorem isO_forces2 : IsO (frB (qq k)) (fun C => FF (ofReal C.φ + D.phi1 C + D.vv C) (ofReal C.ψ + D.psi1 C) -
      FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C)) (Wt (-(R₂ k : ℤ) + 4 * qq k) one1) ∧
    IsO (frB (qq k)) (fun C => br (D.vv C) (D.psi1 C)) (Wt (-(R₂ k : ℤ) + 4 * qq k) one1) := by
  have hv := D.isO_vv
  have h1 := D.isO_phi1B
  have h2 := D.isO_psi1B
  have hq : (0 : ℤ) ≤ qq k := Nat.cast_nonneg _
  -- the first derivatives of the sum of the old and the new stream functions
  have da : ∀ i : Fin 3, i ≠ 0 → IsO (frB (qq k)) (fun C => pd i (ofReal C.φ + D.phi1 C)) (Wt (qq k) one1) :=
    fun i hi => (((isO_dphi hi).up hq).add ((h1.pdB i).of_eq (by ring))).congr' fun C => (map_add _ _ _).symm
  have dv : ∀ i : Fin 3, i ≠ 0 → IsO (frB (qq k)) (fun C => pd i (D.vv C)) (Wt (-(R₂ k : ℤ) + qq k) one1) :=
    fun i _ => hv.pdB i
  have dl : ∀ i : Fin 3, i ≠ 0 → IsO (frB (qq k)) (fun C => pd i (lap (D.vv C))) (Wt (-(R₂ k : ℤ) + 3 * qq k) one1) :=
    fun i _ => (hv.lapB.pdB i).of_eq (by ring)
  have dla : ∀ i : Fin 3, i ≠ 0 → IsO (frB (qq k)) (fun C => pd i (lap (ofReal C.φ + D.phi1 C)))
      (Wt (3 * qq k) one1) := fun i _ => by
    have e1 := ((isO_dphi (k := k) (c := qq k) (i := 1) (by decide)).pdB 1).add
      ((isO_dphi (k := k) (c := qq k) (i := 2) (by decide)).pdB 2)
    have e2 := (((e1.pdB i).up (b := 3 * qq k) (by linarith)).add ((h1.lapB.pdB i).of_eq (b := 3 * qq k) (by ring)))
    refine e2.congr' fun C => ?_
    rw [lap_add, map_add (pd i) (lap (ofReal C.φ : SF3 ℂ))]; rfl
  constructor
  · have t1 := (hv.lapB.pdB 0).up (b := -(R₂ k : ℤ) + 4 * qq k) (by linarith)
    have t2 := IsO.brB (F := fun C => ofReal C.φ + D.phi1 C) (G := fun C => lap (D.vv C)) da dl
      (d := -(R₂ k : ℤ) + 4 * qq k) (by linarith)
    have t3 := IsO.brB (F := fun C => D.vv C) (G := fun C => lap (ofReal C.φ + D.phi1 C)) dv dla
      (d := -(R₂ k : ℤ) + 4 * qq k) (by linarith)
    have hR : (0 : ℤ) ≤ R₂ k := Nat.cast_nonneg _
    have t4 := IsO.brB (F := fun C => D.vv C) (G := fun C => lap (D.vv C)) dv dl
      (d := -(R₂ k : ℤ) + 4 * qq k) (by linarith)
    exact (((t1.add t2).add t3).add t4).congr' fun C => (FF_add _ _ _).symm
  · exact IsO.brB (F := fun C => D.vv C) (G := fun C => D.psi1 C) dv (fun i _ => h2.pdB i) (by linarith)

theorem FF_loc {a b a' b' : SF3 ℂ} {p : Pt 3} (h : ⇑a =ᶠ[𝓝 p] ⇑a') (h' : ⇑b =ᶠ[𝓝 p] ⇑b') :
    ⇑(FF a b) =ᶠ[𝓝 p] ⇑(FF a' b') ∧ ⇑(GG a b) =ᶠ[𝓝 p] ⇑(GG a' b') := by
  have d : ∀ {f g : SF3 ℂ} (_ : ⇑f =ᶠ[𝓝 p] ⇑g) (i : Fin 3), ⇑(pd i f) =ᶠ[𝓝 p] ⇑(pd i g) :=
    fun h i => D_congr_of_eventuallyEq h _
  have l : ∀ {f g : SF3 ℂ} (_ : ⇑f =ᶠ[𝓝 p] ⇑g), ⇑(lap f) =ᶠ[𝓝 p] ⇑(lap g) := fun h => by
    filter_upwards [d (d h 1) 1, d (d h 2) 2] with q a b
    rw [lap, lap, coe_add, coe_add, Pi.add_apply, Pi.add_apply, a, b]
  constructor
  · filter_upwards [d (l h) 0, d h 1, d h 2, d (l h) 1, d (l h) 2, d h' 1, d h' 2, d (l h') 1, d (l h') 2] with
      q a0 a1 a2 a3 a4 a5 a6 a7 a8
    simp only [FF, br, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, a0, a1, a2, a3, a4, a5,
      a6, a7, a8]
  · filter_upwards [d h' 0, d h 1, d h 2, d h' 1, d h' 2] with q a0 a1 a2 a3 a4
    simp only [GG, br, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, a0, a1, a2, a3, a4]

theorem ev_split {X Y Z W : SF3 ℂ} {p : Pt 3} (h : ⇑X =ᶠ[𝓝 p] ⇑Y) : ⇑(X - Z) =ᶠ[𝓝 p] ⇑((W - Z) + (Y - W)) := by
  filter_upwards [h] with q hq
  rw [coe_sub, Pi.sub_apply, hq, coe_add, Pi.add_apply, coe_sub, Pi.sub_apply, coe_sub, Pi.sub_apply]; ring

/-- **Property (a)**, for complex functions. -/
theorem forces_final : ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ k → ∀ p : Pt 3, p 0 ≤ C.tf - 1 / C.gr →
    ‖pdw w (FF (ofReal C.φ + D.phif C) (ofReal C.ψ + D.psif C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p‖ ≤ 2 * C.Λ⁻¹ ∧
    ‖pdw w (GG (ofReal C.φ + D.phif C) (ofReal C.ψ + D.psif C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p‖ ≤ 2 * C.Λ⁻¹ := by
  obtain ⟨q1, -, -, q4, -, -⟩ := ints k
  have he : -(R₂ k : ℤ) + 4 * qq k + qq k * k ≤ -(qq k : ℤ) := by rw [q4]; linarith
  have b1 := D.isO_forces2.1.boundB he
  have b2 := D.isO_forces2.2.boundB he
  filter_upwards [D.forces1, b1, b2, ev_J1_sub (k := k), D.supp_layer] with C f1 b1 b2 hJ hs w hw p hp
  have hg := C.gr_pos
  have hΛ := C.Λ_pos
  have hΛi := inv_pos.2 hΛ
  have hp2 : p 0 < C.tf - 1 / (2 * C.gr) := by
    have : 1 / (2 * C.gr) < 1 / C.gr := one_div_lt_one_div_of_lt hg (by linarith)
    linarith
  have hp3 : p 0 < C.tf := by have : 0 < 1 / C.gr := by positivity
                              linarith
  by_cases hr : p ∈ (frB (qq k)).R C
  · -- in the core of the pump
    have hcore := frB_core hJ hr
    obtain ⟨e1, e2⟩ := D.before_off hp2
    have a1 : ⇑(ofReal C.φ + D.phif C : SF3 ℂ) =ᶠ[𝓝 p] ⇑(ofReal C.φ + D.phi1 C + D.vv C : SF3 ℂ) := by
      filter_upwards [e1] with q hq
      rw [coe_add, Pi.add_apply, hq, add_assoc, coe_add (ofReal C.φ), Pi.add_apply]
    have a2 : ⇑(ofReal C.ψ + D.psif C : SF3 ℂ) =ᶠ[𝓝 p] ⇑(ofReal C.ψ + D.psi1 C : SF3 ℂ) := by
      filter_upwards [e2] with q hq
      rw [coe_add, Pi.add_apply, hq]; rfl
    obtain ⟨c1, c2⟩ := FF_loc a1 a2
    -- the bound for the first part
    have k1 : ‖pdw w (FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p‖ ≤ C.Λ⁻¹ ∧
        ‖pdw w (GG (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p‖ ≤ C.Λ⁻¹ := by
      by_cases hz : |C.gz 0 p| < 4 ∧ |C.gz 1 p| < 4
      · exact f1 w hw p hr.1.1 hp3 hz.1 hz.2
      · rw [not_and_or, not_lt, not_lt] at hz
        have z1 : ⇑(ofReal C.φ + D.phi1 C : SF3 ℂ) =ᶠ[𝓝 p] ⇑(ofReal C.φ : SF3 ℂ) := by
          filter_upwards [(D.sz_phi1 C).near hz] with q hq
          rw [coe_add, Pi.add_apply, hq]; exact add_zero _
        have z2 : ⇑(ofReal C.ψ + D.psi1 C : SF3 ℂ) =ᶠ[𝓝 p] ⇑(ofReal C.ψ : SF3 ℂ) := by
          filter_upwards [(D.sz_psi1 C).near hz] with q hq
          rw [coe_add, Pi.add_apply, hq]; exact add_zero _
        obtain ⟨d1, d2⟩ := FF_loc z1 z2
        have d1' : ⇑(FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
            ⇑(0 : SF3 ℂ) := by
          filter_upwards [d1] with q hq
          rw [coe_sub, Pi.sub_apply, hq, sub_self]; rfl
        have d2' : ⇑(GG (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
            ⇑(0 : SF3 ℂ) := by
          filter_upwards [d2] with q hq
          rw [coe_sub, Pi.sub_apply, hq, sub_self]; rfl
        rw [(pdw_congr_of_eventuallyEq d1' w).eq_of_nhds, (pdw_congr_of_eventuallyEq d2' w).eq_of_nhds, pdw_zero]
        change ‖(0 : ℂ)‖ ≤ _ ∧ ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; exact ⟨hΛi.le, hΛi.le⟩
    have hsmall : C.Λ ^ (-(qq k : ℤ) + 1) / 4 ≤ C.Λ⁻¹ := by
      have h1 : C.Λ ^ (-(qq k : ℤ) + 1) ≤ C.Λ ^ (-1 : ℤ) := Λz_le C (by linarith)
      rw [zpow_neg_one] at h1
      linarith
    constructor
    · have e : ⇑(FF (ofReal C.φ + D.phif C) (ofReal C.ψ + D.psif C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
          ⇑((FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - FF (ofReal C.φ) (ofReal C.ψ)) +
            (FF (ofReal C.φ + D.phi1 C + D.vv C) (ofReal C.ψ + D.psi1 C) -
              FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C)) : SF3 ℂ) := by
        exact ev_split c1
      rw [(pdw_congr_of_eventuallyEq e w).eq_of_nhds, pdw_add]
      refine (norm_add_le _ _).trans ?_
      have := b1 w hw p hr
      linarith [k1.1]
    · have hψ : ⇑(br (D.vv C) (ofReal C.ψ + D.psi1 C) : SF3 ℂ) =ᶠ[𝓝 p] ⇑(br (D.vv C) (D.psi1 C) : SF3 ℂ) := by
        have h1 := (core_loc hcore).1
        have h2 := fun i => D_congr_of_eventuallyEq h1 (Pi.single i (1 : ℝ))
        filter_upwards [h2 1, h2 2] with q q1 q2
        have q1' : pd 1 (ofReal C.ψ : SF3 ℂ) q = 0 := q1.trans (congrArg (fun F : SF3 ℂ => F q) (pd_const 1 (0 : ℂ)))
        have q2' : pd 2 (ofReal C.ψ : SF3 ℂ) q = 0 := q2.trans (congrArg (fun F : SF3 ℂ => F q) (pd_const 2 (0 : ℂ)))
        simp only [br, map_add, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, q1', q2', zero_add]
      have e : ⇑(GG (ofReal C.φ + D.phif C) (ofReal C.ψ + D.psif C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
          ⇑((GG (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - GG (ofReal C.φ) (ofReal C.ψ)) +
            br (D.vv C) (D.psi1 C) : SF3 ℂ) := by
        have h3 := ev_split (W := GG (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C)) (Z := GG (ofReal C.φ) (ofReal C.ψ)) c2
        rw [GG_add] at h3
        filter_upwards [h3, hψ] with q hq hq2
        rw [hq, coe_add, Pi.add_apply, hq2, coe_add, Pi.add_apply]
      rw [(pdw_congr_of_eventuallyEq e w).eq_of_nhds, pdw_add]
      refine (norm_add_le _ _).trans ?_
      have := b2 w hw p hr
      linarith [k1.2]
  · -- outside of the core there is no layer
    have hout : p ∉ Ks C := fun hK => hr ⟨⟨hK.1, hp2⟩, by
      have h1 : 1 / (8 * C.L) < 1 / (2 * C.L) := one_div_lt_one_div_of_lt (by linarith [C.L_pos]) (by linarith [C.L_pos])
      exact ⟨hK.2.1.trans_lt h1, hK.2.2.trans_lt h1⟩⟩
    have hn := (isClosed_Ks C).isOpen_compl.mem_nhds hout
    have z1 : ⇑(ofReal C.φ + D.phif C : SF3 ℂ) =ᶠ[𝓝 p] ⇑(ofReal C.φ : SF3 ℂ) := by
      filter_upwards [hn] with q hq
      have : D.phif C q = 0 := by_contra fun h => hq (hs.1 q h)
      rw [coe_add, Pi.add_apply, this, add_zero]
    have z2 : ⇑(ofReal C.ψ + D.psif C : SF3 ℂ) =ᶠ[𝓝 p] ⇑(ofReal C.ψ : SF3 ℂ) := by
      filter_upwards [hn] with q hq
      have : D.psif C q = 0 := by_contra fun h => hq (hs.2 q h)
      rw [coe_add, Pi.add_apply, this, add_zero]
    obtain ⟨d1, d2⟩ := FF_loc z1 z2
    have d1' : ⇑(FF (ofReal C.φ + D.phif C) (ofReal C.ψ + D.psif C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
        ⇑(0 : SF3 ℂ) := by
      filter_upwards [d1] with q hq
      rw [coe_sub, Pi.sub_apply, hq, sub_self]; rfl
    have d2' : ⇑(GG (ofReal C.φ + D.phif C) (ofReal C.ψ + D.psif C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
        ⇑(0 : SF3 ℂ) := by
      filter_upwards [d2] with q hq
      rw [coe_sub, Pi.sub_apply, hq, sub_self]; rfl
    rw [(pdw_congr_of_eventuallyEq d1' w).eq_of_nhds, (pdw_congr_of_eventuallyEq d2' w).eq_of_nhds, pdw_zero]
    change ‖(0 : ℂ)‖ ≤ _ ∧ ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; constructor <;> positivity

end LayerData

end MHD
