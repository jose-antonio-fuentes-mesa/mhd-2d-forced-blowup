/-
Section 5.1 of the paper: functions `F(t, z, θ)` of a fast phase `θ = ν Y₁`; the operators `d_a`,
`[·,·]`, `𝓛`, `𝓣` of (5.2), and the pull-back `F ↦ F^♯` (Lemma 5.1).
-/
import Mhd.Phase.Algebra
import Mhd.Background.Labels

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The algebra of the profiles: smooth complex functions of `(t, z₁, z₂, θ)`. -/
abbrev Prof := SF (Pt 4) ℂ

/-- A real coefficient as a profile. -/
abbrev rc (f : SF (Pt 4) ℝ) : Prof := ofReal f

/-- `F` does not depend on `θ`. -/
def Slow {𝕜 : Type*} [RCLike 𝕜] (F : SF (Pt 4) 𝕜) : Prop := pd 3 F = 0

theorem Slow.eval {𝕜 : Type*} [RCLike 𝕜] {F : SF (Pt 4) 𝕜} (h : Slow F) (t x y θ θ' : ℝ) :
    F ![t, x, y, θ] = F ![t, x, y, θ'] := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => F ![t, x, y, s]) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (![t, x, y, s] : Pt 4)) (Pi.single 3 1) s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_const s t
      · simpa using hasDerivAt_const s x
      · simpa using hasDerivAt_const s y
      · simpa using hasDerivAt_id' s
    have h2 := (F.differentiableAt ![t, x, y, s]).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    have := congrArg (fun G : SF (Pt 4) 𝕜 => G ![t, x, y, s]) h
    exact this
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) θ θ'

theorem Slow.add {𝕜 : Type*} [RCLike 𝕜] {F G : SF (Pt 4) 𝕜} (h : Slow F) (h' : Slow G) :
    Slow (F + G) := by rw [Slow, map_add, h, h', add_zero]
theorem Slow.mul {𝕜 : Type*} [RCLike 𝕜] {F G : SF (Pt 4) 𝕜} (h : Slow F) (h' : Slow G) :
    Slow (F * G) := by rw [Slow, pd_mul, h, h']; ring
theorem Slow.neg {𝕜 : Type*} [RCLike 𝕜] {F : SF (Pt 4) 𝕜} (h : Slow F) : Slow (-F) := by
  rw [Slow, map_neg, h, neg_zero]
theorem Slow.const {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) : Slow (SF.const c : SF (Pt 4) 𝕜) := pd_const _ _
theorem Slow.pd {𝕜 : Type*} [RCLike 𝕜] {F : SF (Pt 4) 𝕜} (h : Slow F) (i : Fin 4) :
    Slow (SF.pd i F) := by rw [Slow, pd_comm, h, map_zero]
theorem Slow.rc {F : SF (Pt 4) ℝ} (h : Slow F) : Slow (rc F) := by rw [Slow, pd_ofReal, h, map_zero]
theorem slow_lift {𝕜 : Type*} [RCLike 𝕜] (f : SF ℝ 𝕜) : Slow (lift 0 f : SF (Pt 4) 𝕜) :=
  pd_lift_ne (by decide) f

namespace Config

variable {k : ℕ} (C : Config k)

/-! ### The operators -/

/-- `y_a = ∂_{z_a} Y₁`. -/
def ya (a : Fin 2) : SF (Pt 4) ℝ := pd (zi a) (C.YY 0)

/-- The derivation `d_a = y_a ∂_θ + ν⁻¹ ∂_{z_a}`. -/
def dd (a : Fin 2) : Derivation ℂ Prof Prof :=
  (rc (C.ya a)) • (pd 3 : Derivation ℂ Prof Prof) + ((C.ν⁻¹ : ℝ) : ℂ) • (pd (zi a) : Derivation ℂ Prof Prof)

theorem dd_eq (a : Fin 2) (F : Prof) : C.dd a F =
    rc (C.ya a) * pd 3 F + const ((C.ν⁻¹ : ℝ) : ℂ) * pd (zi a) F := rfl

theorem slow_ya (a : Fin 2) : Slow (C.ya a) := by
  rw [Slow, ya, pd_comm, pd3_YY, map_zero]

theorem pd_ya (a b : Fin 2) : pd (zi b) (C.ya a) = pd (zi a) (C.ya b) := pd_comm _ _ _

/-- The derivations `d₁` and `d₂` commute. -/
theorem dd_comm (F : Prof) : C.dd 0 (C.dd 1 F) = C.dd 1 (C.dd 0 F) := by
  have h1 := C.pd_ya 0 1
  have h3 := fun a => (C.slow_ya a).rc
  simp only [Slow] at h3
  simp only [dd_eq, map_add, pd_mul, pd_const, h3, pd_ofReal, h1]
  rw [pd_comm (zi 1) 3, pd_comm (zi 0) 3, pd_comm (zi 1) (zi 0)]
  ring

/-- The matrix `G = Ψ⁻¹ Ψ⁻ᵀ`. -/
def gm (a b : Fin 2) : SF (Pt 4) ℝ := C.psii a 0 * C.psii b 0 + C.psii a 1 * C.psii b 1

theorem gm_zero_zero : C.gm 0 0 = C.kap := by
  change C.psi 1 1 * C.psi 1 1 + -C.psi 0 1 * -C.psi 0 1 = _
  rw [kap_eq]; ring

theorem pd_gm {i : Fin 4} (hi : i ≠ 0) (a b : Fin 2) : pd i (C.gm a b) = 0 := by
  simp only [gm, map_add, pd_mul, pd_psii_ne C hi]; ring

theorem dd_gm (c a b : Fin 2) : C.dd c (rc (C.gm a b)) = 0 := by
  rw [dd_eq, pd_ofReal, pd_ofReal, C.pd_gm (by decide), C.pd_gm (zi_ne_zero c)]; simp

/-- The bracket `[F, K]` of (5.2). -/
def brk (F K : Prof) : Prof := brD (C.dd 0) (C.dd 1) F K

/-- The Laplacian `𝓛F = G^{ab} d_a d_b F` of (5.2). -/
def lp (F : Prof) : Prof := lapD (C.dd 0) (C.dd 1) (rc (C.gm 0 0)) (rc (C.gm 0 1)) (rc (C.gm 1 1)) F

/-- The transport `𝓣F = ∂ₜF + v̂·∇_zF + ν e₁ ∂_θF` of (5.2). -/
def tr : Derivation ℂ Prof Prof :=
  (pd 0 : Derivation ℂ Prof Prof) + (rc (C.vh 0)) • (pd 1 : Derivation ℂ Prof Prof) +
    (rc (C.vh 1)) • (pd 2 : Derivation ℂ Prof Prof) +
    (rc (const C.ν * C.ee 0)) • (pd 3 : Derivation ℂ Prof Prof)

theorem tr_eq (F : Prof) : C.tr F = pd 0 F + rc (C.vh 0) * pd 1 F + rc (C.vh 1) * pd 2 F +
    rc (const C.ν * C.ee 0) * pd 3 F := rfl

theorem brk_eq (F K : Prof) : C.brk F K = C.dd 0 F * C.dd 1 K - C.dd 1 F * C.dd 0 K := rfl

theorem lp_eq (F : Prof) : C.lp F = rc (C.gm 0 0) * C.dd 0 (C.dd 0 F) +
    2 * rc (C.gm 0 1) * C.dd 0 (C.dd 1 F) + rc (C.gm 1 1) * C.dd 1 (C.dd 1 F) := rfl

theorem lp_add (F K : Prof) : C.lp (F + K) = C.lp F + C.lp K := by
  simp only [lp_eq, map_add]; ring

theorem brk_add_left (F F' K : Prof) : C.brk (F + F') K = C.brk F K + C.brk F' K := by
  simp only [brk_eq, map_add]; ring

theorem brk_add_right (F K K' : Prof) : C.brk F (K + K') = C.brk F K + C.brk F K' := by
  simp only [brk_eq, map_add]; ring

theorem brk_self (F : Prof) : C.brk F F = 0 := by rw [brk_eq]; ring

theorem brk_anti (F K : Prof) : C.brk F K = -C.brk K F := by simp only [brk_eq]; ring

/-! ### The pull-back -/

/-- The entries of `Ψ⁻¹` as functions of time. -/
def psiiT (a j : Fin 2) : SF ℝ ℝ := !![C.Ψ 1 1, -C.Ψ 0 1; -C.Ψ 1 0, C.Ψ 0 0] a j

theorem lift_psiiT (a j : Fin 2) : (lift 0 (C.psiiT a j) : SF (Pt 4) ℝ) = C.psii a j := by
  fin_cases a <;> fin_cases j
  · rfl
  · exact map_neg _ _
  · exact map_neg _ _
  · rfl

/-- The slow variables `z = Λ Ψ(t)⁻¹ x`, as functions of `(t, x)`. -/
def gz (a : Fin 2) : SF3 ℝ := const C.Λ * (lift 0 (C.psiiT a 0) * X 1 + lift 0 (C.psiiT a 1) * X 2)

/-- The change of variables `(t, x) ↦ (t, z, 0)`. -/
def gsl : Fin 4 → SF3 ℝ := ![X 0, C.gz 0, C.gz 1, 0]

/-- The change of variables `(t, x) ↦ (t, z, ν Y₁(t, z))`. -/
def gsh : Fin 4 → SF3 ℝ := ![X 0, C.gz 0, C.gz 1, const C.ν * subst C.gsl (C.YY 0)]

/-- The pull-back `F^♯(t, x) = F(t, z, ν Y₁(t, z))`, (5.1). -/
def sh : Prof →+* SF3 ℂ := subst C.gsh

/-- The pull-back of real functions. -/
def shr : SF (Pt 4) ℝ →+* SF3 ℝ := subst C.gsh

theorem sh_rc (f : SF (Pt 4) ℝ) : C.sh (rc f) = ofReal (C.shr f) := rfl

theorem sh_const (c : ℂ) : C.sh (const c) = const c := rfl

/-- On slow functions the pull-back does not involve the phase. -/
theorem shr_slow {f : SF (Pt 4) ℝ} (h : Slow f) : C.shr f = subst C.gsl f := by
  ext p
  have e1 : (fun i => C.gsh i p) = ![p 0, C.gz 0 p, C.gz 1 p, C.gsh 3 p] := by
    ext i; fin_cases i <;> rfl
  have e2 : (fun i => C.gsl i p) = ![p 0, C.gz 0 p, C.gz 1 p, 0] := by ext i; fin_cases i <;> rfl
  rw [shr, subst_apply, subst_apply, e1, e2]
  exact h.eval _ _ _ _ _

theorem gsh_three : C.gsh 3 = const C.ν * C.shr (C.YY 0) := by
  rw [C.shr_slow (C.pd3_YY 0)]; rfl

theorem shr_lift (f : SF ℝ ℝ) : C.shr (lift 0 f) = lift 0 f := rfl

theorem shr_psii (a j : Fin 2) : C.shr (C.psii a j) = lift 0 (C.psiiT a j) := by
  rw [← lift_psiiT]; rfl

theorem pd_gz (a j : Fin 2) : pd (xi j) (C.gz a) = const C.Λ * lift 0 (C.psiiT a j) := by
  have h0 := xi_ne_zero j
  rw [gz, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_lift_ne (Ne.symm h0), pd_lift_ne (Ne.symm h0)]
  fin_cases j <;> simp [xi, pd_X]

/-- The derivative in `x` of a pull-back. -/
theorem pdx_shr (f : SF (Pt 4) ℝ) (j : Fin 2) : pd (xi j) (C.shr f) =
    C.shr (pd 1 f) * (const C.Λ * lift 0 (C.psiiT 0 j)) +
      C.shr (pd 2 f) * (const C.Λ * lift 0 (C.psiiT 1 j)) + C.shr (pd 3 f) * pd (xi j) (C.gsh 3) := by
  rw [shr, pd_subst, Fin.sum_univ_four]
  simp only [ofReal_real]
  have e0 : pd (xi j) (C.gsh 0) = 0 := pd_X_ne (Ne.symm (xi_ne_zero j))
  have e1 : pd (xi j) (C.gsh 1) = _ := C.pd_gz 0 j
  have e2 : pd (xi j) (C.gsh 2) = _ := C.pd_gz 1 j
  rw [e0, e1, e2]; ring

theorem pdx_gsh3 (j : Fin 2) : pd (xi j) (C.gsh 3) =
    const C.ν * (C.shr (C.ya 0) * (const C.Λ * lift 0 (C.psiiT 0 j)) +
      C.shr (C.ya 1) * (const C.Λ * lift 0 (C.psiiT 1 j))) := by
  rw [gsh_three, pd_mul, pd_const, pdx_shr, C.pd3_YY 0, map_zero, zero_mul, add_zero, mul_zero, add_zero]
  rfl

theorem const_lam : (const ((C.lam : ℝ) : ℂ) : SF3 ℂ) = const ((C.Λ : ℝ) : ℂ) * const ((C.ν : ℝ) : ℂ) := by
  rw [← map_mul, ← Complex.ofReal_mul, C.Λν]

theorem ν_mul_inv : (const ((C.ν : ℝ) : ℂ) : SF3 ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← map_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ C.ν_pos.ne', Complex.ofReal_one, map_one]

/-- (5.4): `∇_x F^♯ = λ Ψ⁻ᵀ (dF)^♯`. -/
theorem pdx_sh (F : Prof) (j : Fin 2) : pd (xi j) (C.sh F) = const ((C.lam : ℝ) : ℂ) *
    (lift 0 (ofReal (C.psiiT 0 j)) * C.sh (C.dd 0 F) + lift 0 (ofReal (C.psiiT 1 j)) * C.sh (C.dd 1 F)) := by
  have h1 : pd (xi j) (C.sh F) = C.sh (pd 0 F) * ofReal (pd (xi j) (C.gsh 0)) +
      C.sh (pd 1 F) * ofReal (pd (xi j) (C.gsh 1)) + C.sh (pd 2 F) * ofReal (pd (xi j) (C.gsh 2)) +
      C.sh (pd 3 F) * ofReal (pd (xi j) (C.gsh 3)) := by
    rw [sh, pd_subst, Fin.sum_univ_four]
  have e0 : pd (xi j) (C.gsh 0) = 0 := pd_X_ne (Ne.symm (xi_ne_zero j))
  have e1 : pd (xi j) (C.gsh 1) = _ := C.pd_gz 0 j
  have e2 : pd (xi j) (C.gsh 2) = _ := C.pd_gz 1 j
  rw [h1, e0, e1, e2, pdx_gsh3, dd_eq, dd_eq, const_lam]
  simp only [map_mul, map_add, map_zero, ofReal_const, sh_rc, sh_const, lift_ofReal]
  have h2 := C.ν_mul_inv
  change _ = const ((C.Λ : ℝ) : ℂ) * const ((C.ν : ℝ) : ℂ) *
    (ofReal (lift 0 (C.psiiT 0 j)) * (ofReal (C.shr (C.ya 0)) * C.sh (pd 3 F) +
      const ((C.ν⁻¹ : ℝ) : ℂ) * C.sh (pd 1 F)) + ofReal (lift 0 (C.psiiT 1 j)) *
      (ofReal (C.shr (C.ya 1)) * C.sh (pd 3 F) + const ((C.ν⁻¹ : ℝ) : ℂ) * C.sh (pd 2 F)))
  linear_combination (-(const ((C.Λ : ℝ) : ℂ) * (ofReal (lift 0 (C.psiiT 0 j)) * C.sh (pd 1 F) +
    ofReal (lift 0 (C.psiiT 1 j)) * C.sh (pd 2 F)))) * h2

end Config

end MHD
