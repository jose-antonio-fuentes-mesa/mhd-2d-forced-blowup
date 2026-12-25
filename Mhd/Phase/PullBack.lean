/-
Lemma 5.1 of the paper: the bracket, the Laplacian and the transport by the pump of a pull-back, and the
formula (5.3) for the increments of the forces.
-/
import Mhd.Phase.Defs

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

namespace Config

variable {k : ℕ} (C : Config k)

/-- The entries of `Ψ⁻¹` as complex functions of `(t, x)`. -/
def pc (a j : Fin 2) : SF3 ℂ := lift 0 (ofReal (C.psiiT a j))

theorem pdx_sh' (F : Prof) (j : Fin 2) : pd (xi j) (C.sh F) = const ((C.lam : ℝ) : ℂ) *
    (C.pc 0 j * C.sh (C.dd 0 F) + C.pc 1 j * C.sh (C.dd 1 F)) := C.pdx_sh F j

theorem pdx_pc (a j i : Fin 2) : pd (xi i) (C.pc a j) = 0 := pd_lift_ne (Ne.symm (xi_ne_zero i)) _

theorem det_psiiT (t : ℝ) : C.psiiT 0 0 t * C.psiiT 1 1 t - C.psiiT 0 1 t * C.psiiT 1 0 t = 1 := by
  have h := C.lin.det t
  change C.Ψ 1 1 t * C.Ψ 0 0 t - -C.Ψ 0 1 t * -C.Ψ 1 0 t = 1
  linarith

theorem det_pc : C.pc 0 0 * C.pc 1 1 - C.pc 0 1 * C.pc 1 0 = 1 := by
  ext p
  have h := C.det_psiiT (p 0)
  change ((C.psiiT 0 0 (p 0) : ℝ) : ℂ) * ((C.psiiT 1 1 (p 0) : ℝ) : ℂ) -
    ((C.psiiT 0 1 (p 0) : ℝ) : ℂ) * ((C.psiiT 1 0 (p 0) : ℝ) : ℂ) = 1
  exact_mod_cast h

theorem sh_gm (a b : Fin 2) : C.sh (rc (C.gm a b)) = C.pc a 0 * C.pc b 0 + C.pc a 1 * C.pc b 1 := by
  rw [sh_rc, gm, map_add, map_mul, map_mul, shr_psii, shr_psii, shr_psii, shr_psii, map_add, map_mul,
    map_mul]
  rfl

/-- Lemma 5.1, first formula: `{F^♯, K^♯} = λ² [F, K]^♯`. -/
theorem br_sh (F K : Prof) : br (C.sh F) (C.sh K) = const ((C.lam : ℝ) : ℂ) ^ 2 * C.sh (C.brk F K) := by
  have h1 := fun F : Prof => C.pdx_sh' F 0
  have h2 := fun F : Prof => C.pdx_sh' F 1
  change ∀ F, pd 1 (C.sh F) = _ at h1
  change ∀ F, pd 2 (C.sh F) = _ at h2
  rw [br, h1, h2, h1, h2, brk_eq, map_sub, map_mul, map_mul]
  linear_combination (const ((C.lam : ℝ) : ℂ) ^ 2 *
    (C.sh (C.dd 0 F) * C.sh (C.dd 1 K) - C.sh (C.dd 1 F) * C.sh (C.dd 0 K))) * C.det_pc

/-- Lemma 5.1, second formula: `Δ F^♯ = λ² (𝓛F)^♯`. -/
theorem lap_sh (F : Prof) : lap (C.sh F) = const ((C.lam : ℝ) : ℂ) ^ 2 * C.sh (C.lp F) := by
  have h1 := fun F : Prof => C.pdx_sh' F 0
  have h2 := fun F : Prof => C.pdx_sh' F 1
  have p1 := fun a j => C.pdx_pc a j 0
  have p2 := fun a j => C.pdx_pc a j 1
  change ∀ F, pd 1 (C.sh F) = _ at h1
  change ∀ F, pd 2 (C.sh F) = _ at h2
  change ∀ a j, pd 1 (C.pc a j) = 0 at p1
  change ∀ a j, pd 2 (C.pc a j) = 0 at p2
  rw [lap, h1, h2]
  simp only [pd_mul, map_add, pd_const, p1, p2, h1, h2, mul_zero, add_zero, lp_eq, map_mul, sh_gm]
  have e2 : C.sh (2 : Prof) = 2 := map_ofNat C.sh 2
  rw [e2, C.dd_comm F]
  ring

/-! ### The transport by the pump -/

theorem contDiff_id0 : ContDiff ℝ ∞ (fun p : Pt 3 => p 0) := (X 0).contDiff

/-- The components of the velocity of the pump. -/
def uu : Fin 2 → SF3 ℝ := ![-pd 2 C.φ, pd 1 C.φ]

/-- The transport `∂ₜa + u·∇a` by the pump. -/
def Tu (a : SF3 ℝ) : SF3 ℝ := pd 0 a + C.uu 0 * pd 1 a + C.uu 1 * pd 2 a

theorem Tu_eq (a : SF3 ℝ) : C.Tu a = pd 0 a + br C.φ a := by
  change pd 0 a + -pd 2 C.φ * pd 1 a + pd 1 C.φ * pd 2 a = pd 0 a + (pd 1 C.φ * pd 2 a - pd 2 C.φ * pd 1 a)
  ring

/-- `(Ψ⁻¹)' = -Ψ⁻¹ D` on `(t_a, t_b)`. -/
theorem d1_psiiT {t : ℝ} (ht : t ∈ C.Ia) (a j : Fin 2) :
    d1 (C.psiiT a j) t = -(C.psiiT a 0 t * Dmat C.φ 0 j t + C.psiiT a 1 t * Dmat C.φ 1 j t) := by
  have h := C.lin.ode t (Ioo_subset_Icc_self ht)
  have htr : Dmat C.φ 0 0 t = -Dmat C.φ 1 1 t := by
    have e00 : Dmat C.φ 0 0 t = -(pd 1 (pd 2 C.φ) (org t)) := rfl
    have e11 : Dmat C.φ 1 1 t = pd 1 (pd 2 C.φ) (org t) := rfl
    rw [e00, e11]
  fin_cases a <;> fin_cases j
  · change d1 (C.Ψ 1 1) t = -(C.Ψ 1 1 t * Dmat C.φ 0 0 t + -C.Ψ 0 1 t * Dmat C.φ 1 0 t)
    rw [h, Fin.sum_univ_two, htr]; ring
  · change d1 (-C.Ψ 0 1) t = -(C.Ψ 1 1 t * Dmat C.φ 0 1 t + -C.Ψ 0 1 t * Dmat C.φ 1 1 t)
    rw [map_neg, coe_neg, Pi.neg_apply, h, Fin.sum_univ_two, htr]; ring
  · change d1 (-C.Ψ 1 0) t = -(-C.Ψ 1 0 t * Dmat C.φ 0 0 t + C.Ψ 0 0 t * Dmat C.φ 1 0 t)
    rw [map_neg, coe_neg, Pi.neg_apply, h, Fin.sum_univ_two, htr]; ring
  · change d1 (C.Ψ 0 0) t = -(-C.Ψ 1 0 t * Dmat C.φ 0 1 t + C.Ψ 0 0 t * Dmat C.φ 1 1 t)
    rw [h, Fin.sum_univ_two, htr]; ring

/-- `Ψ⁻¹Ψ = Id` and `ΨΨ⁻¹ = Id`. -/
theorem psi_psiiT (t : ℝ) (i j : Fin 2) : C.Ψ i 0 t * C.psiiT 0 j t + C.Ψ i 1 t * C.psiiT 1 j t =
    if i = j then 1 else 0 := by
  have h := C.lin.det t
  fin_cases i <;> fin_cases j
  · change C.Ψ 0 0 t * C.Ψ 1 1 t + C.Ψ 0 1 t * -C.Ψ 1 0 t = 1; linarith
  · change C.Ψ 0 0 t * -C.Ψ 0 1 t + C.Ψ 0 1 t * C.Ψ 0 0 t = 0; ring
  · change C.Ψ 1 0 t * C.Ψ 1 1 t + C.Ψ 1 1 t * -C.Ψ 1 0 t = 0; ring
  · change C.Ψ 1 0 t * -C.Ψ 0 1 t + C.Ψ 1 1 t * C.Ψ 0 0 t = 1; linarith

/-- The changes of variables `x ↦ z ↦ x` are inverse to each other. -/
theorem shr_xx (i : Fin 2) : C.shr (C.xx i) = X (xi i) := by
  ext p
  have h0 := C.psi_psiiT (p 0) i 0
  have h1 := C.psi_psiiT (p 0) i 1
  have hΛ := C.Λ_pos.ne'
  change C.Λ⁻¹ * (C.Ψ i 0 (p 0) * (C.Λ * (C.psiiT 0 0 (p 0) * p 1 + C.psiiT 0 1 (p 0) * p 2)) +
    C.Ψ i 1 (p 0) * (C.Λ * (C.psiiT 1 0 (p 0) * p 1 + C.psiiT 1 1 (p 0) * p 2))) = p (xi i)
  have e : C.Λ⁻¹ * (C.Ψ i 0 (p 0) * (C.Λ * (C.psiiT 0 0 (p 0) * p 1 + C.psiiT 0 1 (p 0) * p 2)) +
      C.Ψ i 1 (p 0) * (C.Λ * (C.psiiT 1 0 (p 0) * p 1 + C.psiiT 1 1 (p 0) * p 2))) =
      (C.Ψ i 0 (p 0) * C.psiiT 0 0 (p 0) + C.Ψ i 1 (p 0) * C.psiiT 1 0 (p 0)) * p 1 +
        (C.Ψ i 0 (p 0) * C.psiiT 0 1 (p 0) + C.Ψ i 1 (p 0) * C.psiiT 1 1 (p 0)) * p 2 := by
    field_simp; ring
  rw [e, h0, h1]
  fin_cases i <;> simp [xi]

theorem shr_EE (w : List (Fin 3)) : C.shr (C.EE w) = pdw w C.φ := by
  rw [shr, EE, subst_subst]
  have : (fun i => subst C.gsh (C.gx i)) = fun i => X i := by
    funext i
    fin_cases i
    · rfl
    · exact C.shr_xx 0
    · exact C.shr_xx 1
  rw [this, subst_X_self]

/-- The transport of the slow variables is `v̂`. -/
theorem Tu_gz (a : Fin 2) {p : Pt 3} (hp : p 0 ∈ C.Ia) : C.Tu (C.gz a) p = C.shr (C.vh a) p := by
  have h1 := congrArg (fun F : SF3 ℝ => F p) (C.pd_gz a 0)
  have h2 := congrArg (fun F : SF3 ℝ => F p) (C.pd_gz a 1)
  have h0 : pd 0 (C.gz a) p = C.Λ * (d1 (C.psiiT a 0) (p 0) * p 1 + d1 (C.psiiT a 1) (p 0) * p 2) := by
    have : pd 0 (C.gz a) = const C.Λ * (lift 0 (d1 (C.psiiT a 0)) * X 1 +
        lift 0 (d1 (C.psiiT a 1)) * X 2) := by
      rw [gz, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_lift_self, pd_lift_self,
        pd_X_ne (by decide), pd_X_ne (by decide)]
      ring
    rw [this]; rfl
  have hx0 := congrArg (fun F : SF3 ℝ => F p) (C.shr_xx 0)
  have hx1 := congrArg (fun F : SF3 ℝ => F p) (C.shr_xx 1)
  have hE1 := congrArg (fun F : SF3 ℝ => F p) (C.shr_EE [1])
  have hE2 := congrArg (fun F : SF3 ℝ => F p) (C.shr_EE [2])
  have hP := fun j => congrArg (fun F : SF3 ℝ => F p) (C.shr_psii a j)
  have hD : ∀ i j, C.shr (C.DD i j) p = Dmat C.φ i j (p 0) := fun _ _ => rfl
  have e1 : C.shr (C.vh a) p = C.Λ * (C.psiiT a 0 (p 0) * (-pd 2 C.φ p - (Dmat C.φ 0 0 (p 0) * p 1 +
      Dmat C.φ 0 1 (p 0) * p 2)) + C.psiiT a 1 (p 0) * (pd 1 C.φ p - (Dmat C.φ 1 0 (p 0) * p 1 +
      Dmat C.φ 1 1 (p 0) * p 2))) := by
    have : C.shr (C.vh a) = const C.Λ * (C.shr (C.psii a 0) * (-C.shr (C.EE [2]) -
        (C.shr (C.DD 0 0) * C.shr (C.xx 0) + C.shr (C.DD 0 1) * C.shr (C.xx 1))) +
        C.shr (C.psii a 1) * (C.shr (C.EE [1]) - (C.shr (C.DD 1 0) * C.shr (C.xx 0) +
        C.shr (C.DD 1 1) * C.shr (C.xx 1)))) := by
      rw [vh]
      change C.shr (const C.Λ * (C.psii a 0 * (-C.EE [2] - (C.DD 0 0 * C.xx 0 + C.DD 0 1 * C.xx 1)) +
        C.psii a 1 * (C.EE [1] - (C.DD 1 0 * C.xx 0 + C.DD 1 1 * C.xx 1)))) = _
      simp only [map_mul, map_add, map_sub, map_neg]
      rfl
    rw [this]
    simp only [coe_mul, coe_add, coe_sub, coe_neg, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, const_apply, hx0, hx1, hE1, hE2, hP, hD]
    rfl
  rw [e1]
  change pd 0 (C.gz a) p + -(pd 2 C.φ p) * pd 1 (C.gz a) p + pd 1 C.φ p * pd 2 (C.gz a) p = _
  have h1' : pd 1 (C.gz a) p = C.Λ * C.psiiT a 0 (p 0) := h1
  have h2' : pd 2 (C.gz a) p = C.Λ * C.psiiT a 1 (p 0) := h2
  rw [h0, h1', h2', C.d1_psiiT hp, C.d1_psiiT hp]
  ring

/-- The transport of a pull-back of real functions, before the identification of the phase. -/
theorem Tu_shr (f : SF (Pt 4) ℝ) {p : Pt 3} (hp : p 0 ∈ C.Ia) : C.Tu (C.shr f) p =
    C.shr (pd 0 f) p + C.shr (C.vh 0) p * C.shr (pd 1 f) p + C.shr (C.vh 1) p * C.shr (pd 2 f) p +
      C.Tu (C.gsh 3) p * C.shr (pd 3 f) p := by
  have key : C.Tu (C.shr f) = C.shr (pd 0 f) * C.Tu (C.gsh 0) + C.shr (pd 1 f) * C.Tu (C.gsh 1) +
      C.shr (pd 2 f) * C.Tu (C.gsh 2) + C.shr (pd 3 f) * C.Tu (C.gsh 3) := by
    have h := fun i => pd_subst C.gsh f i
    simp only [Fin.sum_univ_four, ofReal_real] at h
    change ∀ i, pd i (C.shr f) = _ at h
    simp only [Tu, h]
    change _ = C.shr (pd 0 f) * _ + C.shr (pd 1 f) * _ + C.shr (pd 2 f) * _ + C.shr (pd 3 f) * _
    simp only [shr]
    ring
  have h0 : C.Tu (C.gsh 0) = 1 := by
    change pd 0 (X 0) + C.uu 0 * pd 1 (X 0) + C.uu 1 * pd 2 (X 0) = 1
    rw [pd_X_self, pd_X_ne (by decide), pd_X_ne (by decide)]; ring
  have h1 : C.Tu (C.gsh 1) p = C.shr (C.vh 0) p := C.Tu_gz 0 hp
  have h2 : C.Tu (C.gsh 2) p = C.shr (C.vh 1) p := C.Tu_gz 1 hp
  rw [key]
  simp only [coe_add, coe_mul, Pi.add_apply, Pi.mul_apply, h0, h1, h2, coe_one, Pi.one_apply]
  ring

/-- The transport of the fast phase is `ν e₁`. -/
theorem Tu_gsh3 {p : Pt 3} (hp : p 0 ∈ C.Ia) : C.Tu (C.gsh 3) p = C.shr (const C.ν * C.ee 0) p := by
  have h1 : C.Tu (C.gsh 3) = const C.ν * C.Tu (C.shr (C.YY 0)) := by
    rw [gsh_three]
    simp only [Tu, pd_mul, pd_const]
    ring
  have h2 := C.Tu_shr (C.YY 0) hp
  rw [C.pd3_YY 0, map_zero] at h2
  rw [h1, coe_mul, Pi.mul_apply, h2, map_mul, coe_mul, Pi.mul_apply, ee, adz, map_add, map_add, map_mul,
    map_mul]
  simp only [coe_add, coe_mul, Pi.add_apply, Pi.mul_apply, coe_zero, Pi.zero_apply, mul_zero, add_zero]
  change C.ν * _ = C.ν * _
  ring

/-- Lemma 5.1, third formula, for real functions. -/
theorem Tu_shr' (f : SF (Pt 4) ℝ) {p : Pt 3} (hp : p 0 ∈ C.Ia) : C.Tu (C.shr f) p =
    C.shr (pd 0 f + C.vh 0 * pd 1 f + C.vh 1 * pd 2 f + const C.ν * C.ee 0 * pd 3 f) p := by
  rw [C.Tu_shr f hp, C.Tu_gsh3 hp]
  simp only [map_add, map_mul, coe_add, coe_mul, Pi.add_apply, Pi.mul_apply]

/-- **Lemma 5.1, third formula:** `(∂ₜ + {φ, ·}) F^♯ = (𝓣F)^♯` for `t ∈ (t_a, t_b)`. -/
theorem transport_sh (F : Prof) {p : Pt 3} (hp : p 0 ∈ C.Ia) :
    (pd 0 (C.sh F) + br (ofReal C.φ) (C.sh F)) p = C.sh (C.tr F) p := by
  -- decompose into real and imaginary parts
  have hF : F = rc (re F) + const Complex.I * rc (re (-(const Complex.I * F))) := by
    ext q
    change F q = ((F q).re : ℂ) + Complex.I * (((-(Complex.I * F q)).re : ℝ) : ℂ)
    have h1 : (-(Complex.I * F q)).re = (F q).im := by simp
    rw [h1, mul_comm]
    exact (Complex.re_add_im (F q)).symm
  have hreal : ∀ f : SF (Pt 4) ℝ, (pd 0 (C.sh (rc f)) + br (ofReal C.φ) (C.sh (rc f))) p =
      C.sh (C.tr (rc f)) p := by
    intro f
    have h1 : (pd 0 (C.sh (rc f)) + br (ofReal C.φ) (C.sh (rc f)) : SF3 ℂ) = ofReal (C.Tu (C.shr f)) := by
      rw [Tu_eq, sh_rc]
      simp only [br, pd_ofReal, map_add, map_sub, map_mul]
    have h2 : C.sh (C.tr (rc f)) = ofReal (C.shr (pd 0 f + C.vh 0 * pd 1 f + C.vh 1 * pd 2 f +
        const C.ν * C.ee 0 * pd 3 f)) := by
      rw [tr_eq, ← sh_rc]
      simp only [pd_ofReal, map_add, map_mul]
    rw [h1, h2, ofReal_apply, ofReal_apply, C.Tu_shr' f hp]
  have h1 := hreal (re F)
  have h2 := hreal (re (-(const Complex.I * F)))
  conv_lhs => rw [hF]
  conv_rhs => rw [hF]
  have e1 : ∀ a b : Prof, (pd 0 (C.sh (a + const Complex.I * b)) +
      br (ofReal C.φ) (C.sh (a + const Complex.I * b)) : SF3 ℂ) =
      (pd 0 (C.sh a) + br (ofReal C.φ) (C.sh a)) +
        const Complex.I * (pd 0 (C.sh b) + br (ofReal C.φ) (C.sh b)) := by
    intro a b
    simp only [map_add, map_mul, sh_const, br, pd_mul, pd_const]; ring
  have e2 : ∀ a b : Prof, C.sh (C.tr (a + const Complex.I * b)) =
      C.sh (C.tr a) + const Complex.I * C.sh (C.tr b) := by
    intro a b
    have : C.tr (a + const Complex.I * b) = C.tr a + const Complex.I * C.tr b := by
      simp only [tr_eq, map_add, pd_mul, pd_const]; ring
    rw [this, map_add, map_mul, sh_const]
  have key : ∀ a b : SF3 ℂ, (a + const Complex.I * b : SF3 ℂ) p = a p + Complex.I * b p := fun _ _ => rfl
  rw [e1, e2, key, key, h1, h2]

/-! ### The increments (5.3) -/

end Config

theorem pdw2_eq_zero_of_local {a : SF3 ℂ} {p : Pt 3} {c : ℂ} (h : ⇑a =ᶠ[𝓝 p] ⇑(const c : SF3 ℂ))
    (i : Fin 3) : pd i a p = 0 := by
  have := (D_congr_of_eventuallyEq h (Pi.single i 1)).eq_of_nhds
  rw [pd_eq, this]
  exact congrArg (fun F : SF3 ℂ => F p) (pd_const i c)

/-- The increments of the forces at a point near which the magnetic potential of the pump vanishes and
its vorticity is constant. -/
theorem increments_eq {φ ψ : SF3 ℂ} (φ' ψ' : SF3 ℂ) {p : Pt 3} {w : ℂ}
    (hψ : ⇑ψ =ᶠ[𝓝 p] ⇑(const 0 : SF3 ℂ)) (hφ : ⇑(lap φ) =ᶠ[𝓝 p] ⇑(const w : SF3 ℂ)) :
    (FF (φ + φ') (ψ + ψ') - FF φ ψ) p =
        (pd 0 (lap φ') + br φ (lap φ') + br φ' (lap φ') - br ψ' (lap ψ')) p ∧
      (GG (φ + φ') (ψ + ψ') - GG φ ψ) p = (pd 0 ψ' + br φ ψ' + br φ' ψ') p := by
  have la : ∀ a b : SF3 ℂ, lap (a + b) = lap a + lap b := fun a b => by
    simp only [lap, map_add]; ring
  have h1 := fun i => pdw2_eq_zero_of_local hφ i
  have h2 := fun i => pdw2_eq_zero_of_local hψ i
  -- the derivatives of `Δψ` vanish as well
  have hlψ : ⇑(lap ψ) =ᶠ[𝓝 p] ⇑(const 0 : SF3 ℂ) := by
    have e := fun i => (D_congr_of_eventuallyEq (D_congr_of_eventuallyEq hψ (Pi.single i 1))
      (Pi.single i 1))
    filter_upwards [e 1, e 2] with q q1 q2
    change pd 1 (pd 1 ψ) q + pd 2 (pd 2 ψ) q = 0
    have q1' : pd 1 (pd 1 ψ) q = pd 1 (pd 1 (const 0)) q := q1
    have q2' : pd 2 (pd 2 ψ) q = pd 2 (pd 2 (const 0)) q := q2
    rw [q1', q2', pd_const, pd_const, map_zero, map_zero]
    simp
  have h3 := fun i => pdw2_eq_zero_of_local hlψ i
  constructor
  · simp only [FF, la, br, map_add, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      h1, h2, h3]
    ring
  · simp only [GG, br, map_add, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h2]
    ring

namespace Config

variable {k : ℕ} (C : Config k)

/-- The amplitude `Γ λ⁻²` of the layer. -/
def ampl : ℝ := C.Γ * (C.lam ^ 2)⁻¹

theorem ampl_mul : C.ampl * C.lam ^ 2 = C.Γ := by
  have := C.lam_pos
  rw [ampl]; field_simp

/-- **(5.3)**, the increments of the forces produced by the layer `Γλ⁻²Φ^♯`, `Γλ⁻²𝐀^♯`. -/
theorem increments_sh (Φ AA : Prof) {p : Pt 3} (hp : p 0 ∈ C.Ia) {w : ℂ}
    (hψ : ⇑(ofReal C.ψ : SF3 ℂ) =ᶠ[𝓝 p] ⇑(const 0 : SF3 ℂ))
    (hφ : ⇑(lap (ofReal C.φ) : SF3 ℂ) =ᶠ[𝓝 p] ⇑(const w : SF3 ℂ)) :
    (FF (ofReal C.φ + const ((C.ampl : ℝ) : ℂ) * C.sh Φ)
        (ofReal C.ψ + const ((C.ampl : ℝ) : ℂ) * C.sh AA) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p =
      (C.Γ : ℂ) * C.sh (C.tr (C.lp Φ) + const ((C.Γ : ℝ) : ℂ) * C.brk Φ (C.lp Φ) -
        const ((C.Γ : ℝ) : ℂ) * C.brk AA (C.lp AA)) p ∧
    (GG (ofReal C.φ + const ((C.ampl : ℝ) : ℂ) * C.sh Φ)
        (ofReal C.ψ + const ((C.ampl : ℝ) : ℂ) * C.sh AA) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p =
      (C.ampl : ℂ) * C.sh (C.tr AA + const ((C.Γ : ℝ) : ℂ) * C.brk Φ AA) p := by
  obtain ⟨h1, h2⟩ := increments_eq (const ((C.ampl : ℝ) : ℂ) * C.sh Φ) (const ((C.ampl : ℝ) : ℂ) * C.sh AA)
    hψ hφ
  have hΓ : ((C.ampl : ℝ) : ℂ) * ((C.lam : ℝ) : ℂ) ^ 2 = ((C.Γ : ℝ) : ℂ) := by
    rw [← C.ampl_mul]; push_cast; ring
  have hlap : ∀ F : Prof, lap (const ((C.ampl : ℝ) : ℂ) * C.sh F) = const ((C.Γ : ℝ) : ℂ) * C.sh (C.lp F) := by
    intro F
    have : lap (const ((C.ampl : ℝ) : ℂ) * C.sh F) = const ((C.ampl : ℝ) : ℂ) * lap (C.sh F) := by
      simp only [lap, pd_mul, pd_const, mul_zero, add_zero]; ring
    rw [this, lap_sh, ← hΓ, map_mul, map_pow]; ring
  have hbr : ∀ (a b : ℂ) (F K : SF3 ℂ), br (const a * F) (const b * K) = const (a * b) * br F K := by
    intro a b F K
    simp only [br, pd_mul, pd_const, map_mul]; ring
  have hbr' : ∀ (b : ℂ) (F K : SF3 ℂ), br F (const b * K) = const b * br F K := by
    intro b F K
    simp only [br, pd_mul, pd_const]; ring
  have t1 := C.transport_sh (C.lp Φ) hp
  have t2 := C.transport_sh AA hp
  constructor
  · rw [h1, hlap, hlap, hbr', hbr, hbr, br_sh, br_sh]
    simp only [pd_mul, pd_const, map_add, map_sub, map_mul, sh_const, coe_add, coe_sub, coe_mul,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, const_apply, mul_zero, add_zero,
      coe_pow, Pi.pow_apply] at t1 ⊢
    linear_combination (C.Γ : ℂ) * t1 + ((C.Γ : ℂ) * C.sh (C.brk Φ (C.lp Φ)) p -
      (C.Γ : ℂ) * C.sh (C.brk AA (C.lp AA)) p) * hΓ
  · rw [h2, hbr', hbr, br_sh]
    simp only [pd_mul, pd_const, map_add, map_mul, sh_const, coe_add, coe_mul,
      Pi.add_apply, Pi.mul_apply, const_apply, mul_zero, add_zero,
      coe_pow, Pi.pow_apply] at t2 ⊢
    linear_combination (C.ampl : ℂ) * t2 + (C.ampl : ℂ) * C.sh (C.brk Φ AA) p * hΓ

end Config

end MHD
