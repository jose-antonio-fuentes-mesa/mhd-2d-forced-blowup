/-
Section 9.3 of the paper: the supports of the layer, and the correction `v` of the stream function.
-/
import Mhd.Final.Global

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### Supports -/

theorem supZ_Ev {C : Config k} {R : ℝ} {X : Fm} (h : ∀ i, SupZ R (X.co i)) (w : Prof) : SupZ R (C.Ev w X) := by
  have hs : Fm.Sup X.coeff.support X := fun j hj => Finsupp.notMem_support_iff.1 hj
  rw [Config.Ev_eq hs]; exact SupZ.sum fun i _ => (h i).mul_right _

theorem supZ_Bo {C : Config k} {Z : Prof} (h : SupZ 1 Z) : SupZ 3 (C.Bo Z) :=
  (h.NS.mono (by norm_num)).add (Config.supZ_Sl _)

theorem Ev_zero_at {C : Config k} {I : Finset (ℕ × ℤ)} {X : Fm} (h : Fm.Sup I X) (hI : ∀ i ∈ I, PJ i)
    {p : Pt 4} (hp : C.wP p = 0) : C.Ev C.wP X p = 0 := by
  rw [Config.Ev_eq h, SF.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 := (hI i hi).1
  change X.co i p * (C.wP p ^ i.1 * C.Eph i.2 p) = 0
  rw [hp, zero_pow (by omega)]; ring

theorem wP_zero_at {C : Config k} {p : Pt 4} (h : p 0 ≤ C.tB) : C.wP p = 0 := by
  change ((C.etw (p 0) * C.rhoT (p 0) : ℝ) : ℂ) = 0
  rw [C.etw_zero (h.trans (by have := inv_pos.2 (C.pw_pos 182); linarith))]; simp

/-- The time at which the layer is switched on. -/
def tOn (C : Config k) : ℝ := C.τ 0 + 1 / (2 * C.L)

theorem tOn_lt (C : Config k) : C.τ 0 < tOn C ∧ tOn C < C.τ 1 - C.Λ⁻¹ ∧ tOn C < C.tB := by
  have h1 := C.on_lt
  have h2 := C.Λinv_pos
  have h3 := C.τ1_le_tB
  have h4 : 0 < 1 / (2 * C.L) := by have := C.L_pos; positivity
  have e : tOn C = C.τ 0 + 1 / (2 * C.L) := rfl
  exact ⟨by linarith, by linarith, by linarith⟩

namespace LayerData

variable (D : LayerData k) (C : Config k)

theorem supZ_Phi : SupZ 3 (D.Phi C) := by
  refine ((supZ_Bo (D.h1.inX.supZ C)).mul_left _).add (supZ_Ev (fun i => ?_) _)
  rw [Config.co_BF]
  by_cases hi : i.2 = 0
  · rw [hi, Config.Bl, ite_eq_left rfl]; exact supZ_Bo (D.h2.cl.zZ C i)
  · exact ((D.h2.cl.zZ C i).Bl hi).mono (by norm_num)

theorem supZ_AA : SupZ 3 (D.AA C) := by
  refine ((((D.h1.inX.supA C).mono (by norm_num)).mul_left _).add ?_).add
    (supZ_Ev (fun i => (D.h2.cl.zA C i).mono (by norm_num)) _)
  have h : SupZ 3 (rc (X 2 * chi2)) := (supZ_chi2.mul_left _).ofReal
  have h2 := (h.mul_left (const (((C.Γ⁻¹ * C.ν : ℝ) : ℂ)) * rc (lift 0 C.sigma))).neg
  exact h2

theorem supZ_Er : SupZ 1 (D.Er C) := by
  refine ((D.h1.inX.supZ C).Ef.mul_left _).add (supZ_Ev (fun i => ?_) _)
  rw [Config.co_ElF, Config.El]
  split_ifs
  · exact (D.h2.cl.zZ C i).Ef
  · exact ((D.h2.cl.zZ C i).Xl _ _).lrl _

theorem etb_zero_at {p : Pt 4} (h : p 0 ≤ tOn C) : (rc (lift 0 C.etb) : Prof) p = 0 := by
  change ((C.etb (p 0) : ℝ) : ℂ) = 0
  rw [C.etb_zero h]; simp

/-- Before the time `τ₀ + 1/(2L)` there is no layer. -/
theorem zero_before {p : Pt 4} (h : p 0 ≤ tOn C) : D.Phi C p = 0 ∧ D.AA C p = 0 ∧ D.Er C p = 0 := by
  obtain ⟨-, h2, h3⟩ := tOn_lt C
  have hb := etb_zero_at C h
  have hw := wP_zero_at (C := C) (p := p) (by linarith)
  have hσ : C.sigma (p 0) = 0 := Config.sigma_before (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · change (rc (lift 0 C.etb) : Prof) p * _ + C.Ev C.wP (C.BF (D.Zw C)) p = 0
    rw [hb, Ev_zero_at (Config.Sup_BF (D.h2.cl.supZ C)) D.h2.pj hw]; ring
  · change (rc (lift 0 C.etb) : Prof) p * _ + -(_ * ((C.sigma (p 0) : ℝ) : ℂ) * _) + C.Ev C.wP (D.Aw C) p = 0
    rw [hb, hσ, Ev_zero_at (D.h2.cl.supA C) D.h2.pj hw]; simp
  · change (rc (lift 0 C.etb) : Prof) p * _ + C.Ev C.wP (C.ElF (D.Zw C)) p = 0
    have h5 : Fm.Sup D.I (C.ElF (D.Zw C)) := (D.h2.cl.supZ C).cmap _
    rw [hb, Ev_zero_at h5 D.h2.pj hw]; ring

end LayerData

/-- `x = Λ⁻¹Ψz` is small if `z` is bounded. -/
theorem x_small {C : Config k} {p : Pt 3} (h0 : |C.gz 0 p| ≤ 3) (h1 : |C.gz 1 p| ≤ 3) (i : Fin 2) :
    |p (xi i)| ≤ 6 * C.L / C.Λ := by
  have hL := C.L_pos
  have hΛ := C.Λ_pos
  have h := congrArg (fun F : SF3 ℝ => F p) (C.shr_xx i)
  change C.Λ⁻¹ * (C.Ψ i 0 (p 0) * C.gz 0 p + C.Ψ i 1 (p 0) * C.gz 1 p) = p (xi i) at h
  have b0 := C.lin.bound (p 0) i 0
  have b1 := C.lin.bound (p 0) i 1
  rw [← h, abs_mul, abs_of_pos (inv_pos.2 hΛ)]
  have h2 : |C.Ψ i 0 (p 0) * C.gz 0 p + C.Ψ i 1 (p 0) * C.gz 1 p| ≤ C.L * 3 + C.L * 3 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul b0 h0 (abs_nonneg _) hL.le
    · rw [abs_mul]; exact mul_le_mul b1 h1 (abs_nonneg _) hL.le
  calc C.Λ⁻¹ * _ ≤ C.Λ⁻¹ * (C.L * 3 + C.L * 3) := by gcongr
    _ = _ := by field_simp; ring

/-- A function of `(t, x)` that vanishes where `|z₁| > 3` or `|z₂| > 3`. -/
def Sz (C : Config k) (F : SF3 ℂ) : Prop := ∀ p, (3 < |C.gz 0 p| ∨ 3 < |C.gz 1 p|) → F p = 0
/-- A function of `(t, x)` that vanishes before the switching on of the layer. -/
def Soff (C : Config k) (F : SF3 ℂ) : Prop := ∀ p : Pt 3, p 0 ≤ tOn C → F p = 0

theorem sz_sh {C : Config k} {F : Prof} (h : SupZ 3 F) : Sz C (C.sh F) := fun p hp =>
  h.apply (p := fun i => C.gsh i p) hp
theorem st_sh {C : Config k} {F : Prof} (h : ∀ p : Pt 4, p 0 ≤ tOn C → F p = 0) : Soff C (C.sh F) := fun p hp =>
  h (fun i => C.gsh i p) hp

section SzClosure

variable {C : Config k} {F G : SF3 ℂ}

theorem Sz.mul_left (h : Sz C F) (G : SF3 ℂ) : Sz C (G * F) := fun p hp => by
  rw [coe_mul, Pi.mul_apply, h p hp, mul_zero]
theorem Sz.mul_right (h : Sz C F) (G : SF3 ℂ) : Sz C (F * G) := fun p hp => by
  rw [coe_mul, Pi.mul_apply, h p hp, zero_mul]
theorem Sz.sub (h : Sz C F) (h' : Sz C G) : Sz C (F - G) := fun p hp => by
  rw [coe_sub, Pi.sub_apply, h p hp, h' p hp, sub_zero]
theorem Soff.mul_left (h : Soff C F) (G : SF3 ℂ) : Soff C (G * F) := fun p hp => by
  rw [coe_mul, Pi.mul_apply, h p hp, mul_zero]
theorem Soff.sub (h : Soff C F) (h' : Soff C G) : Soff C (F - G) := fun p hp => by
  rw [coe_sub, Pi.sub_apply, h p hp, h' p hp, sub_zero]

theorem Sz.near (h : Sz C F) {p : Pt 3} (hp : 4 ≤ |C.gz 0 p| ∨ 4 ≤ |C.gz 1 p|) : ⇑F =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) := by
  have o0 : IsOpen {q : Pt 3 | 3 < |C.gz 0 q|} := isOpen_lt continuous_const (C.gz 0).continuous.abs
  have o1 : IsOpen {q : Pt 3 | 3 < |C.gz 1 q|} := isOpen_lt continuous_const (C.gz 1).continuous.abs
  have ho : IsOpen {q : Pt 3 | 3 < |C.gz 0 q| ∨ 3 < |C.gz 1 q|} := o0.union o1
  filter_upwards [ho.mem_nhds (hp.imp (fun h => by linarith) fun h => by linarith)] with q hq using h q hq

theorem Soff.near (h : Soff C F) {p : Pt 3} (hp : p 0 < tOn C) : ⇑F =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) := by
  have ho : IsOpen {q : Pt 3 | q 0 < tOn C} := isOpen_lt (continuous_apply 0) continuous_const
  filter_upwards [ho.mem_nhds hp] with q hq using h q (le_of_lt hq)

theorem Sz.x_le (h : Sz C F) {p : Pt 3} (hp : F p ≠ 0) (i : Fin 2) : |p (xi i)| ≤ 6 * C.L / C.Λ := by
  have : ¬(3 < |C.gz 0 p| ∨ 3 < |C.gz 1 p|) := fun h' => hp (h p h')
  rw [not_or, not_lt, not_lt] at this
  exact x_small this.1 this.2 i

theorem six_le (C : Config k) : 6 * C.L / C.Λ ≤ 1 := by
  rw [div_le_one C.Λ_pos]; linarith [C.Λ_big, C.L_pos]

theorem Sz.supX (h : Sz C F) : SupX 1 F := fun t x y hxy => by
  by_contra h'
  have h0 := h.x_le h' 0
  have h1 := h.x_le h' 1
  have h2 := six_le C
  change |x| ≤ _ at h0
  change |y| ≤ _ at h1
  rcases hxy with h3 | h3 <;> linarith

end SzClosure

/-! ### The correction -/

theorem pdw_newt {R : ℝ} {F : SF3 ℂ} (h : SupX R F) (w : List (Fin 3)) :
    SupX R (pdw w F) ∧ pdw w (newt F) = newt (pdw w F) := by
  induction w with
  | nil => exact ⟨h, rfl⟩
  | cons i w ih => exact ⟨ih.1.pd i, by rw [pdw_cons, ih.2, pd_newt ih.1, pdw_cons]⟩

/-- **The Newtonian potential of a function in a class.** -/
theorem isO_newt {J : Config k → Set ℝ} {c : ℕ} {a : ℤ} {F : Fam k 3 ℂ} (h : IsO (fr3 J c) F (Wt a one1))
    (hs : ∀ C, Sz C (F C)) : IsO (fr3 J c) (fun C => newt (F C)) (Wt a one1) := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N + 1, ?_⟩
  filter_upwards [hN, ev_const_le_L (k := k) (knewt + (2 * 1 + 2 * 1) ^ 3)] with C h1 h2 p hp
  obtain ⟨hs1, hs2⟩ := pdw_newt (hs C).supX w
  obtain ⟨t, x, y, rfl⟩ := pt3_cases p
  have hz := Λz_pos C a
  have hL := pow_pos C.L_pos N
  have hw := (wcost_pos ((fr3 J c).cost_pos C) w).le
  obtain ⟨s1, s2⟩ := small_x hp.2.1 hp.2.2
  have h8 : 1 / (8 * C.L) ≤ 1 := by
    rw [div_le_one (by linarith [C.L_pos])]; linarith [C.one_le_L]
  have h3 := norm_newt_le hs1 (t := t) (x := x) (y := y) (R' := 1) (B := wcost ((fr3 J c).cost C) w * C.L ^ N * C.Λ ^ a)
    le_rfl le_rfl (s1.trans h8) (s2.trans h8) fun x' y' => by
      by_cases hz' : |C.gz 0 ![t, x', y']| < 4 ∧ |C.gz 1 ![t, x', y']| < 4
      · have := h1 ![t, x', y'] ⟨hp.1, hz'⟩
        rwa [Wt_one] at this
      · rw [not_and_or, not_lt, not_lt] at hz'
        have e := (pdw_congr_of_eventuallyEq ((hs C).near hz') w).eq_of_nhds
        rw [e, pdw_zero]
        change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]; positivity
  rw [hs2, Wt_one]
  refine h3.trans ?_
  calc _ ≤ C.L * (wcost ((fr3 J c).cost C) w * C.L ^ N * C.Λ ^ a) := by gcongr
    _ = _ := by ring

namespace LayerData

variable (D : LayerData k)

/-- **The correction** `v` of the stream function, (9.5). -/
def vc (C : Config k) : SF3 ℂ := C.sh (rc chi2) * (const ((C.Γ : ℝ) : ℂ) * newt (C.sh (D.Er C)))

/-- The corrected stream function `φ̃⁽²⁾`. -/
def phi2 (C : Config k) : SF3 ℂ := D.phi1 C - D.vc C

theorem sz_Er (C : Config k) : Sz C (C.sh (D.Er C)) := sz_sh ((D.supZ_Er C).mono (by norm_num))

/-- (9.7): the correction is very small. -/
theorem isO_vc : IsO (fr3 J0 (qq k)) (fun C => D.vc C) (Wt (-(R₂ k : ℤ)) one1) := by
  have hq := qq_ge k
  obtain ⟨q1, q2, q3, q4, -, -⟩ := ints k
  have hJ : ∀ᶠ C : Config k in ev k, J0 C ⊆ C.Ia := by
    filter_upwards [ev_J1_sub (k := k)] with C h t ht using h ⟨ht.1, ht.2.trans_le C.tf_lt_tb⟩
  have h1 := isO_newt D.isO_shEr fun C => D.sz_Er C
  have h2 : IsO (fr3 J0 (qq k)) (fun C : Config k => C.sh (rc chi2)) (Wt 0 one1) :=
    ((isO_chi2 (J := J0) (s := 1)).ofReal (𝕜 := ℂ)).sh hJ (by omega)
  have h3 : IsO (fr3 J0 (qq k)) (fun C : Config k => (const ((C.Γ : ℝ) : ℂ) : SF3 ℂ)) (Wt 200 one1) :=
    isO_const_wt ⟨0, Eventually.of_forall fun C => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos C.Γ_pos, pow_zero, one_mul]; exact C.Γ_z.le⟩
  exact h2.coef_mul (h3.coef_mul h1 (d := -(R₂ k : ℤ)) (by rw [q3, q4]; linarith)) (by linarith)

theorem sz_vc (C : Config k) : Sz C (D.vc C) := (sz_sh supZ_chi2.ofReal).mul_right _

theorem st_vc (C : Config k) : Soff C (D.vc C) := by
  refine Soff.mul_left (Soff.mul_left (fun p hp => ?_) _) _
  obtain ⟨t, x, y, rfl⟩ := pt3_cases p
  have h := norm_newt_le (D.sz_Er C).supX (t := t) (x := x) (y := y) (R' := max 1 (max |x| |y|)) (B := 0) le_rfl
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    fun x' y' => by
      have : C.sh (D.Er C) ![t, x', y'] = 0 := st_sh (fun _ hp => (D.zero_before C hp).2.2) _ hp
      rw [this, norm_zero]
  rw [mul_zero] at h
  exact norm_le_zero_iff.1 h

theorem sz_phi1 (C : Config k) : Sz C (D.phi1 C) := (sz_sh (D.supZ_Phi C)).mul_left _
theorem st_phi1 (C : Config k) : Soff C (D.phi1 C) := (st_sh fun _ hp => (D.zero_before C hp).1).mul_left _
theorem sz_psi1 (C : Config k) : Sz C (D.psi1 C) := (sz_sh (D.supZ_AA C)).mul_left _
theorem st_psi1 (C : Config k) : Soff C (D.psi1 C) := (st_sh fun _ hp => (D.zero_before C hp).2.1).mul_left _
theorem sz_phi2 (C : Config k) : Sz C (D.phi2 C) := (D.sz_phi1 C).sub (D.sz_vc C)
theorem st_phi2 (C : Config k) : Soff C (D.phi2 C) := (D.st_phi1 C).sub (D.st_vc C)

end LayerData

end MHD
