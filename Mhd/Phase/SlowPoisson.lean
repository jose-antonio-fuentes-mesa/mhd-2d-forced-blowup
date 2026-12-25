/-
Section 5.3 of the paper: the slow Poisson equation (Lemma 5.3).
-/
import Mhd.Phase.Cutoff
import Mhd.Phase.Newton

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Potentials of functions multiplied by functions of time -/

theorem newt_time_mul {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (f : SF ℝ 𝕜) :
    newt (lift 0 f * F) = lift 0 f * newt F := by
  ext p
  have e : ∀ G : SF3 𝕜, (lift 0 f * G : SF3 𝕜) p = f (p 0) * G p := fun _ => rfl
  rw [newt_apply (h.mul_left _), e, newt_apply h, mul_neg]
  congr 1
  rw [newtC, newtC, MeasureTheory.convolution_def, MeasureTheory.convolution_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change TauCeti.planarNewtonianKernel w • onC (lift 0 f * F) _ =
    f (p 0) * (TauCeti.planarNewtonianKernel w • onC F _)
  rw [toC_apply, onC_apply, onC_apply]
  change TauCeti.planarNewtonianKernel w • (f (p 0) * F _) = _
  rw [mul_smul_comm]

namespace Config

variable {k : ℕ} (C : Config k)

/-- The change of variables `(t, x) ↦ (t, Ψ⁻¹x, 0)`. -/
def gi : Fin 4 → SF3 ℝ := ![X 0, lift 0 (C.psiiT 0 0) * X 1 + lift 0 (C.psiiT 0 1) * X 2,
  lift 0 (C.psiiT 1 0) * X 1 + lift 0 (C.psiiT 1 1) * X 2, 0]

/-- The change of variables `(t, z, θ) ↦ (t, Ψz)`. -/
def gs : Fin 3 → SF (Pt 4) ℝ := ![X 0, C.psi 0 0 * X 1 + C.psi 0 1 * X 2, C.psi 1 0 * X 1 + C.psi 1 1 * X 2]

/-- The function `(2π)⁻¹ ∫ log|Ψ(t)(z - z')| ξ(t, z') dz'`. -/
def S0 (ξ : SF (Pt 4) 𝕜) : SF (Pt 4) 𝕜 := subst C.gs (newt (subst C.gi ξ))

/-- The operator `𝓢` of (5.10). -/
def Sl (ξ : SF (Pt 4) 𝕜) : SF (Pt 4) 𝕜 := SF.ofReal chi2 * C.S0 ξ

/-- `Ψ` as a matrix of functions of `(t, x)`. -/
def psT (i j : Fin 2) : SF3 ℝ := lift 0 (C.Ψ i j)
/-- `Ψ⁻¹` as a matrix of functions of `(t, x)`. -/
def piT (i j : Fin 2) : SF3 ℝ := lift 0 (C.psiiT i j)

theorem det_psi : C.psi 0 0 * C.psi 1 1 - C.psi 0 1 * C.psi 1 0 = 1 := by
  ext p; exact C.lin.det (p 0)

theorem psii_00 : C.psii 0 0 = C.psi 1 1 := rfl
theorem psii_01 : C.psii 0 1 = -C.psi 0 1 := rfl
theorem psii_10 : C.psii 1 0 = -C.psi 1 0 := rfl
theorem psii_11 : C.psii 1 1 = C.psi 0 0 := rfl

variable {C}

theorem supX_gi {R : ℝ} {ξ : SF (Pt 4) 𝕜} (h : SupZ R ξ) : SupX (2 * C.L * R) (subst C.gi ξ) := by
  intro t x y hxy
  set a := C.psiiT 0 0 t * x + C.psiiT 0 1 t * y with ha
  set b := C.psiiT 1 0 t * x + C.psiiT 1 1 t * y with hb
  have e : (fun i => C.gi i ![t, x, y]) = ![t, a, b, 0] := by
    ext i; fin_cases i <;> rfl
  rw [subst_apply, e]
  refine h _ _ _ _ ?_
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  have hL := C.L_pos
  have key : ∀ i : Fin 2, |C.Ψ i 0 t * a + C.Ψ i 1 t * b| ≤ 2 * C.L * R := by
    intro i
    have b1 := C.lin.bound t i 0
    have b2 := C.lin.bound t i 1
    calc _ ≤ |C.Ψ i 0 t * a| + |C.Ψ i 1 t * b| := abs_add_le _ _
      _ ≤ C.L * R + C.L * R := by
          rw [abs_mul, abs_mul]
          have := hc.1; have := hc.2
          gcongr
      _ = _ := by ring
  have e0 : C.Ψ 0 0 t * a + C.Ψ 0 1 t * b = x := by
    have h1 := C.psi_psiiT t 0 0
    have h2 := C.psi_psiiT t 0 1
    simp only [ite_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false] at h1 h2
    rw [ha, hb]; linear_combination x * h1 + y * h2
  have e1 : C.Ψ 1 0 t * a + C.Ψ 1 1 t * b = y := by
    have h1 := C.psi_psiiT t 1 0
    have h2 := C.psi_psiiT t 1 1
    simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false] at h1 h2
    rw [ha, hb]; linear_combination x * h1 + y * h2
  have k0 := key 0
  have k1 := key 1
  rw [e0] at k0
  rw [e1] at k1
  rcases hxy with h | h <;> linarith

theorem slow_S0 (ξ : SF (Pt 4) 𝕜) : Slow (C.S0 ξ) := by
  rw [Slow, S0, pd_subst, Fin.sum_univ_three]
  have h : (3 : Fin 4) ≠ 0 := by decide
  have e0 : pd 3 (C.gs 0) = 0 := pd_X_ne (by decide)
  have e1 : pd 3 (C.gs 1) = 0 := by
    change pd 3 (C.psi 0 0 * X 1 + C.psi 0 1 * X 2) = 0
    simp [pd_psi_ne C h, pd_X]
  have e2 : pd 3 (C.gs 2) = 0 := by
    change pd 3 (C.psi 1 0 * X 1 + C.psi 1 1 * X 2) = 0
    simp [pd_psi_ne C h, pd_X]
  rw [e0, e1, e2]; simp

theorem subst_gs_lift (f : SF ℝ 𝕜) : subst C.gs (lift 0 f) = lift 0 f := rfl
theorem subst_gi_lift (f : SF ℝ 𝕜) : subst C.gi (lift 0 f) = lift 0 f := rfl

/-- The changes of variables are inverse to each other on slow functions. -/
theorem subst_gs_gi {ξ : SF (Pt 4) 𝕜} (h : Slow ξ) : subst C.gs (subst C.gi ξ) = ξ := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have hd := C.lin.det t
  rw [subst_apply, subst_apply]
  have e : (fun i => C.gi i fun j => C.gs j ![t, x, y, θ]) = ![t, x, y, 0] := by
    ext i; fin_cases i
    · rfl
    · change C.Ψ 1 1 t * (C.Ψ 0 0 t * x + C.Ψ 0 1 t * y) + -C.Ψ 0 1 t * (C.Ψ 1 0 t * x + C.Ψ 1 1 t * y) = x
      linear_combination x * hd
    · change -C.Ψ 1 0 t * (C.Ψ 0 0 t * x + C.Ψ 0 1 t * y) + C.Ψ 0 0 t * (C.Ψ 1 0 t * x + C.Ψ 1 1 t * y) = y
      linear_combination y * hd
    · rfl
  rw [e]
  exact h.eval _ _ _ _ _

/-- The derivatives in `x` of `ξ(t, Ψ⁻¹x)`. -/
theorem pdx_gi (ξ : SF (Pt 4) 𝕜) (j : Fin 2) : pd (xi j) (subst C.gi ξ) =
    lift 0 (SF.ofReal (C.psiiT 0 j)) * subst C.gi (pd 1 ξ) +
      lift 0 (SF.ofReal (C.psiiT 1 j)) * subst C.gi (pd 2 ξ) := by
  have h0 := xi_ne_zero j
  rw [pd_subst, Fin.sum_univ_four]
  have e0 : pd (xi j) (C.gi 0) = 0 := pd_X_ne (Ne.symm h0)
  have e1 : ∀ a : Fin 2, pd (xi j) (lift 0 (C.psiiT a 0) * X 1 + lift 0 (C.psiiT a 1) * X 2 : SF3 ℝ) =
      lift 0 (C.psiiT a j) := by
    intro a
    rw [map_add, pd_mul, pd_mul, pd_lift_ne (Ne.symm h0), pd_lift_ne (Ne.symm h0)]
    fin_cases j <;> simp [xi, pd_X]
  have e2 : pd (xi j) (C.gi 1) = _ := e1 0
  have e3 : pd (xi j) (C.gi 2) = _ := e1 1
  have e4 : pd (xi j) (C.gi 3) = 0 := map_zero _
  rw [e0, e2, e3, e4]
  simp only [map_zero, mul_zero, zero_add, add_zero, lift_ofReal]
  ring

/-- The derivatives in `z` of `u(t, Ψz)`. -/
theorem pdz_gs (u : SF3 𝕜) (b : Fin 2) : pd (zi b) (subst C.gs u) =
    SF.ofReal (C.psi 0 b) * subst C.gs (pd 1 u) + SF.ofReal (C.psi 1 b) * subst C.gs (pd 2 u) := by
  have h0 := zi_ne_zero b
  rw [pd_subst, Fin.sum_univ_three]
  have e0 : pd (zi b) (C.gs 0) = 0 := pd_X_ne (Ne.symm h0)
  have e1 : ∀ i : Fin 2, pd (zi b) (C.psi i 0 * X 1 + C.psi i 1 * X 2) = C.psi i b := by
    intro i
    rw [map_add, pd_mul, pd_mul, pd_psi_ne C h0, pd_psi_ne C h0]
    fin_cases b <;> simp [zi, pd_X]
  have e2 : pd (zi b) (C.gs 1) = _ := e1 0
  have e3 : pd (zi b) (C.gs 2) = _ := e1 1
  rw [e0, e2, e3]
  simp only [map_zero, mul_zero, zero_add]
  ring

/-- The derivative in time of `u(t, Ψz)`. -/
theorem pd0_gs (u : SF3 𝕜) : pd 0 (subst C.gs u) = subst C.gs (pd 0 u) +
    SF.ofReal (pd 0 (C.psi 0 0) * X 1 + pd 0 (C.psi 0 1) * X 2) * subst C.gs (pd 1 u) +
    SF.ofReal (pd 0 (C.psi 1 0) * X 1 + pd 0 (C.psi 1 1) * X 2) * subst C.gs (pd 2 u) := by
  rw [pd_subst, Fin.sum_univ_three]
  have e0 : pd 0 (C.gs 0) = 1 := pd_X_self 0
  have e1 : ∀ i : Fin 2, pd 0 (C.psi i 0 * X 1 + C.psi i 1 * X 2) =
      pd 0 (C.psi i 0) * X 1 + pd 0 (C.psi i 1) * X 2 := by
    intro i
    rw [map_add, pd_mul, pd_mul, pd_X_ne (by decide), pd_X_ne (by decide)]; ring
  have e2 : pd 0 (C.gs 1) = _ := e1 0
  have e3 : pd 0 (C.gs 2) = _ := e1 1
  rw [e0, e2, e3, map_one]; ring

variable {R : ℝ} {ξ η : SF (Pt 4) 𝕜}

/-- The composition with `Ψ` of the derivatives in `x` of the potential. -/
theorem gs_pdx_newt (h : SupZ R ξ) (j : Fin 2) :
    subst C.gs (pd (xi j) (newt (subst C.gi ξ))) =
      SF.ofReal (C.psii 0 j) * C.S0 (pd 1 ξ) + SF.ofReal (C.psii 1 j) * C.S0 (pd 2 ξ) := by
  have h0 := supX_gi (C := C) h
  have h1 := supX_gi (C := C) (h.pd 1)
  have h2 := supX_gi (C := C) (h.pd 2)
  rw [pd_newt h0, pdx_gi, newt_add (h1.mul_left _) (h2.mul_left _), newt_time_mul h1, newt_time_mul h2,
    map_add, map_mul, map_mul, subst_gs_lift, subst_gs_lift, lift_ofReal, lift_ofReal, lift_psiiT,
    lift_psiiT]
  rfl

/-- The derivatives in `z` fall on `ξ`. -/
theorem pdz_S0 (h : SupZ R ξ) (b : Fin 2) : pd (zi b) (C.S0 ξ) = C.S0 (pd (zi b) ξ) := by
  have h1 := gs_pdx_newt (C := C) h 0
  have h2 := gs_pdx_newt (C := C) h 1
  change subst C.gs (pd 1 (newt (subst C.gi ξ))) = _ at h1
  change subst C.gs (pd 2 (newt (subst C.gi ξ))) = _ at h2
  have hd := congrArg (SF.ofReal (𝕜 := 𝕜)) C.det_psi
  simp only [map_sub, map_mul, map_one] at hd
  rw [S0, pdz_gs, h1, h2]
  fin_cases b
  · change ofReal (C.psi 0 0) * (ofReal (C.psi 1 1) * C.S0 (pd 1 ξ) + ofReal (-C.psi 1 0) * C.S0 (pd 2 ξ)) +
      ofReal (C.psi 1 0) * (ofReal (-C.psi 0 1) * C.S0 (pd 1 ξ) + ofReal (C.psi 0 0) * C.S0 (pd 2 ξ)) =
        C.S0 (pd 1 ξ)
    simp only [map_neg]
    linear_combination C.S0 (pd 1 ξ) * hd
  · change ofReal (C.psi 0 1) * (ofReal (C.psi 1 1) * C.S0 (pd 1 ξ) + ofReal (-C.psi 1 0) * C.S0 (pd 2 ξ)) +
      ofReal (C.psi 1 1) * (ofReal (-C.psi 0 1) * C.S0 (pd 1 ξ) + ofReal (C.psi 0 0) * C.S0 (pd 2 ξ)) =
        C.S0 (pd 2 ξ)
    simp only [map_neg]
    linear_combination C.S0 (pd 2 ξ) * hd

variable (C) in
/-- The vector field `(Ψ⁻¹)' Ψ z`. -/
def wt (a : Fin 2) : SF (Pt 4) ℝ :=
  pd 0 (C.psii a 0) * (C.psi 0 0 * X 1 + C.psi 0 1 * X 2) +
    pd 0 (C.psii a 1) * (C.psi 1 0 * X 1 + C.psi 1 1 * X 2)

variable (C) in
/-- The vector field `Ψ⁻¹ Ψ' z`. -/
def wt' (a : Fin 2) : SF (Pt 4) ℝ :=
  C.psii a 0 * (pd 0 (C.psi 0 0) * X 1 + pd 0 (C.psi 0 1) * X 2) +
    C.psii a 1 * (pd 0 (C.psi 1 0) * X 1 + pd 0 (C.psi 1 1) * X 2)

/-- The derivative in time of `ξ(t, Ψ⁻¹x)`. -/
theorem pd0_gi (ξ : SF (Pt 4) 𝕜) : pd 0 (subst C.gi ξ) =
    subst C.gi (pd 0 ξ + SF.ofReal (C.wt 0) * pd 1 ξ + SF.ofReal (C.wt 1) * pd 2 ξ) := by
  rw [pd_subst, Fin.sum_univ_four]
  have hx : ∀ i : Fin 2, subst C.gi (C.psi i 0 * X 1 + C.psi i 1 * X 2) = X (xi i) := by
    intro i
    ext p
    have h1 := C.psi_psiiT (p 0) i 0
    have h2 := C.psi_psiiT (p 0) i 1
    change C.Ψ i 0 (p 0) * (C.psiiT 0 0 (p 0) * p 1 + C.psiiT 0 1 (p 0) * p 2) +
      C.Ψ i 1 (p 0) * (C.psiiT 1 0 (p 0) * p 1 + C.psiiT 1 1 (p 0) * p 2) = p (xi i)
    have : C.Ψ i 0 (p 0) * (C.psiiT 0 0 (p 0) * p 1 + C.psiiT 0 1 (p 0) * p 2) +
      C.Ψ i 1 (p 0) * (C.psiiT 1 0 (p 0) * p 1 + C.psiiT 1 1 (p 0) * p 2) =
      (C.Ψ i 0 (p 0) * C.psiiT 0 0 (p 0) + C.Ψ i 1 (p 0) * C.psiiT 1 0 (p 0)) * p 1 +
      (C.Ψ i 0 (p 0) * C.psiiT 0 1 (p 0) + C.Ψ i 1 (p 0) * C.psiiT 1 1 (p 0)) * p 2 := by ring
    rw [this, h1, h2]
    fin_cases i <;> simp [xi]
  have e0 : pd 0 (C.gi 0) = 1 := pd_X_self 0
  have hlift : ∀ a j : Fin 2, (lift 0 (d1 (C.psiiT a j)) : SF3 ℝ) = subst C.gi (pd 0 (C.psii a j)) := by
    intro a j
    rw [← lift_psiiT, pd_lift_self]; rfl
  have e1 : ∀ a : Fin 2, pd 0 (lift 0 (C.psiiT a 0) * X 1 + lift 0 (C.psiiT a 1) * X 2 : SF3 ℝ) =
      subst C.gi (C.wt a) := by
    intro a
    have h1 : subst C.gi (C.psi 0 0 * X 1 + C.psi 0 1 * X 2) = X 1 := hx 0
    have h2 : subst C.gi (C.psi 1 0 * X 1 + C.psi 1 1 * X 2) = X 2 := hx 1
    have h3 : subst C.gi (C.wt a) = subst C.gi (pd 0 (C.psii a 0)) * X 1 +
        subst C.gi (pd 0 (C.psii a 1)) * X 2 := by
      rw [wt, map_add, map_mul, map_mul, h1, h2]
    rw [h3, map_add, pd_mul, pd_mul, pd_lift_self, pd_lift_self,
      pd_X_ne (by decide), pd_X_ne (by decide), hlift, hlift]
    ring
  have e2 : pd 0 (C.gi 1) = _ := e1 0
  have e3 : pd 0 (C.gi 2) = _ := e1 1
  have e4 : pd 0 (C.gi 3) = 0 := map_zero _
  rw [e0, e2, e3, e4]
  simp only [map_zero, map_one, mul_zero, add_zero, map_add, map_mul, subst_ofReal]
  ring

theorem S0_add (h : SupZ R ξ) (h' : SupZ R η) : C.S0 (ξ + η) = C.S0 ξ + C.S0 η := by
  rw [S0, map_add, newt_add (supX_gi h) (supX_gi h'), map_add]; rfl

theorem S0_const_mul (h : SupZ R ξ) (c : 𝕜) : C.S0 (const c * ξ) = const c * C.S0 ξ := by
  rw [S0, map_mul, subst_const, newt_const_mul (supX_gi h), map_mul, subst_const]; rfl

/-- The derivative in time of `𝓢₀[ξ]`. -/
theorem pd0_S0 (h : SupZ R ξ) : pd 0 (C.S0 ξ) =
    C.S0 (pd 0 ξ + SF.ofReal (C.wt 0) * pd 1 ξ + SF.ofReal (C.wt 1) * pd 2 ξ) +
      SF.ofReal (C.wt' 0) * C.S0 (pd 1 ξ) + SF.ofReal (C.wt' 1) * C.S0 (pd 2 ξ) := by
  have h1 := gs_pdx_newt (C := C) h 0
  have h2 := gs_pdx_newt (C := C) h 1
  change subst C.gs (pd 1 (newt (subst C.gi ξ))) = _ at h1
  change subst C.gs (pd 2 (newt (subst C.gi ξ))) = _ at h2
  rw [S0, pd0_gs, h1, h2, pd_newt (supX_gi h), pd0_gi, wt', wt']
  have e : subst C.gs (newt (subst C.gi (pd 0 ξ + SF.ofReal (C.wt 0) * pd 1 ξ +
    SF.ofReal (C.wt 1) * pd 2 ξ))) = C.S0 (pd 0 ξ + SF.ofReal (C.wt 0) * pd 1 ξ +
    SF.ofReal (C.wt 1) * pd 2 ξ) := rfl
  rw [e]
  simp only [map_add, map_mul]
  ring

/-! ### The slow Laplacian -/

variable (C) in
/-- The operator `G^{ab} ∂_{z_a} ∂_{z_b}`. -/
def slap (F : SF (Pt 4) 𝕜) : SF (Pt 4) 𝕜 := SF.ofReal (C.gm 0 0) * pd 1 (pd 1 F) +
  2 * SF.ofReal (C.gm 0 1) * pd 1 (pd 2 F) + SF.ofReal (C.gm 1 1) * pd 2 (pd 2 F)

theorem slap_gs (u : SF3 𝕜) : C.slap (subst C.gs u) = subst C.gs (lap u) := by
  have h1 := fun u : SF3 𝕜 => pdz_gs (C := C) u 0
  have h2 := fun u : SF3 𝕜 => pdz_gs (C := C) u 1
  change ∀ u, pd 1 (subst C.gs u) = _ at h1
  change ∀ u, pd 2 (subst C.gs u) = _ at h2
  have hd := congrArg (SF.ofReal (𝕜 := 𝕜)) C.det_psi
  simp only [map_sub, map_mul, map_one] at hd
  have n1 : (1 : Fin 4) ≠ 0 := by decide
  have n2 : (2 : Fin 4) ≠ 0 := by decide
  have hc : pd 2 (pd 1 u) = pd 1 (pd 2 u) := pd_comm _ _ _
  simp only [slap, lap, gm, h1, h2, psii_00, psii_01, psii_10, psii_11, map_add, map_mul, map_neg,
    pd_mul, pd_ofReal, pd_psi_ne C n1, pd_psi_ne C n2, map_zero, mul_zero, add_zero, hc]
  generalize subst C.gs (pd 1 (pd 1 u)) = u11
  generalize subst C.gs (pd 1 (pd 2 u)) = u12
  generalize subst C.gs (pd 2 (pd 2 u)) = u22
  generalize (ofReal (C.psi 0 0) : SF (Pt 4) 𝕜) = a at *
  generalize (ofReal (C.psi 0 1) : SF (Pt 4) 𝕜) = b at *
  generalize (ofReal (C.psi 1 0) : SF (Pt 4) 𝕜) = c at *
  generalize (ofReal (C.psi 1 1) : SF (Pt 4) 𝕜) = d at *
  linear_combination (u11 + u22) * (a * d - b * c + 1) * hd

/-- **Lemma 5.3:** `G^{ab} ∂_a ∂_b 𝓢₀[ξ] = ξ`. -/
theorem slap_S0 (h : SupZ R ξ) (hs : Slow ξ) : C.slap (C.S0 ξ) = ξ := by
  rw [S0, slap_gs, lap_newt (supX_gi h), subst_gs_gi hs]

/-! ### Symmetries -/

theorem S0_conj (h : SupZ R ξ) : C.S0 (SF.conj ξ) = SF.conj (C.S0 ξ) := by
  rw [S0, subst_conj, newt_conj (supX_gi h)]; rfl

theorem S0_rfl4 (h : SupZ R ξ) : C.S0 (rfl4 ξ) = rfl4 (C.S0 ξ) := by
  have h1 : subst C.gi (rfl4 ξ) = rfl3 (subst C.gi ξ) := by
    ext p
    obtain ⟨t, x, y, rfl⟩ := pt3_cases p
    rw [rfl3_vec, subst_apply, subst_apply, rfl4_apply]
    congr 1
    ext i; fin_cases i
    · rfl
    · change -(C.psiiT 0 0 t * x + C.psiiT 0 1 t * y) = C.psiiT 0 0 t * -x + C.psiiT 0 1 t * -y; ring
    · change -(C.psiiT 1 0 t * x + C.psiiT 1 1 t * y) = C.psiiT 1 0 t * -x + C.psiiT 1 1 t * -y; ring
    · exact neg_zero
  rw [S0, h1, newt_rfl3 (supX_gi h), S0]
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [rfl4_vec, subst_apply, subst_apply]
  set u := newt (subst C.gi ξ)
  have e1 : (fun i => C.gs i ![t, x, y, θ]) =
      ![t, C.Ψ 0 0 t * x + C.Ψ 0 1 t * y, C.Ψ 1 0 t * x + C.Ψ 1 1 t * y] := by
    ext i; fin_cases i <;> rfl
  have e2 : (fun i => C.gs i ![t, -x, -y, -θ]) =
      ![t, -(C.Ψ 0 0 t * x + C.Ψ 0 1 t * y), -(C.Ψ 1 0 t * x + C.Ψ 1 1 t * y)] := by
    ext i; fin_cases i
    · rfl
    · change C.Ψ 0 0 t * -x + C.Ψ 0 1 t * -y = -(C.Ψ 0 0 t * x + C.Ψ 0 1 t * y); ring
    · change C.Ψ 1 0 t * -x + C.Ψ 1 1 t * -y = -(C.Ψ 1 0 t * x + C.Ψ 1 1 t * y); ring
  rw [e1, e2, rfl3_vec]

end Config

end MHD
