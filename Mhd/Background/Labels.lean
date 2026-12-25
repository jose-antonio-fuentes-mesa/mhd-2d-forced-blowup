/-
Lemma 4.2 (the nonlinear part `v̂` of the transport by the pump) and Lemma 4.3 (the straightened labels
`Y₁, Y₂`) of the paper.
-/
import Mhd.Background.Moving

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### The origin is a stagnation point -/

theorem pd_org_of_even {φ : SF3 ℝ} (h : EvenX φ) (t : ℝ) :
    pd 1 φ (org t) = 0 ∧ pd 2 φ (org t) = 0 := by
  have key : ∀ i : Fin 3, i ≠ 0 → pd i φ (org t) = 0 := by
    intro i hi
    have hsym : ∀ s : ℝ, φ (org t + s • Pi.single i (1 : ℝ)) = φ (org t + (-s) • Pi.single i (1 : ℝ)) := by
      intro s
      have e : ∀ s : ℝ, org t + s • (Pi.single i (1 : ℝ) : Pt 3) =
          ![t, if i = 1 then s else 0, if i = 2 then s else 0] := by
        intro s
        ext j
        fin_cases i <;> fin_cases j <;> simp_all [org]
      rw [e, e]
      have := h t (if i = 1 then s else 0) (if i = 2 then s else 0)
      rw [← this]
      congr 2
      ext j; fin_cases j <;> simp [neg_ite]
    have hd : HasDerivAt (fun s : ℝ => φ (org t + s • Pi.single i (1 : ℝ))) (pd i φ (org t)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => org t + s • (Pi.single i (1 : ℝ) : Pt 3)) (Pi.single i 1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Pt 3)).const_add (org t)
      have h2 : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) (org t))
          (org t + (0 : ℝ) • (Pi.single i (1 : ℝ) : Pt 3)) := by
        simpa using (φ.differentiableAt (org t)).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hd' : HasDerivAt (fun s : ℝ => φ (org t + (-s) • Pi.single i (1 : ℝ)))
        (-(pd i φ (org t))) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => φ (org t + s • Pi.single i (1 : ℝ))) (pd i φ (org t)) (-0) := by
        simpa using hd
      have := h3.scomp (0 : ℝ) (hasDerivAt_neg' (0 : ℝ))
      simpa [Function.comp_def] using this
    have h4 := hd.unique (hd'.congr_of_eventuallyEq (Eventually.of_forall hsym))
    linarith
  exact ⟨key 1 (by decide), key 2 (by decide)⟩

namespace Config

variable {k : ℕ} (C : Config k)

/-- The components of `u(t, x) - D(t) x`, `u = ∇^⊥φ`. -/
def ww : Fin 2 → SF (Pt 4) ℝ :=
  ![-C.EE [2] - (C.DD 0 0 * C.xx 0 + C.DD 0 1 * C.xx 1),
    C.EE [1] - (C.DD 1 0 * C.xx 0 + C.DD 1 1 * C.xx 1)]

/-- The vector field `v̂ = Λ Ψ⁻¹ [u(t, x) - D(t) x]` of Lemma 4.2. -/
def vh (a : Fin 2) : SF (Pt 4) ℝ := const C.Λ * (C.psii a 0 * C.ww 0 + C.psii a 1 * C.ww 1)

/-- The matrix `∇u(t, x) - D(t)` at the point `x = Λ⁻¹Ψz`. -/
def grw (i j : Fin 2) : SF (Pt 4) ℝ :=
  !![-C.EE [1, 2] - C.DD 0 0, -C.EE [2, 2] - C.DD 0 1; C.EE [1, 1] - C.DD 1 0, C.EE [2, 1] - C.DD 1 1] i j

theorem Λ_mul_inv : (const C.Λ : SF (Pt 4) ℝ) * const C.Λ⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ C.Λ_pos.ne', map_one]

theorem pdz_ww (b i : Fin 2) : pd (zi b) (C.ww i) =
    const C.Λ⁻¹ * (C.grw i 0 * C.psi 0 b + C.grw i 1 * C.psi 1 b) := by
  have h := zi_ne_zero b
  fin_cases i
  · change pd (zi b) (-C.EE [2] - (C.DD 0 0 * C.xx 0 + C.DD 0 1 * C.xx 1)) = const C.Λ⁻¹ *
      ((-C.EE [1, 2] - C.DD 0 0) * C.psi 0 b + (-C.EE [2, 2] - C.DD 0 1) * C.psi 1 b)
    simp only [map_sub, map_neg, map_add, pd_mul, pdz_EE, pd_xx, pd_DD_ne C h]
    ring
  · change pd (zi b) (C.EE [1] - (C.DD 1 0 * C.xx 0 + C.DD 1 1 * C.xx 1)) = const C.Λ⁻¹ *
      ((C.EE [1, 1] - C.DD 1 0) * C.psi 0 b + (C.EE [2, 1] - C.DD 1 1) * C.psi 1 b)
    simp only [map_sub, map_add, pd_mul, pdz_EE, pd_xx, pd_DD_ne C h]
    ring

theorem pdz_vh (b a : Fin 2) : pd (zi b) (C.vh a) =
    C.psii a 0 * (C.grw 0 0 * C.psi 0 b + C.grw 0 1 * C.psi 1 b) +
      C.psii a 1 * (C.grw 1 0 * C.psi 0 b + C.grw 1 1 * C.psi 1 b) := by
  have h := zi_ne_zero b
  rw [vh, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_psii_ne C h, pd_psii_ne C h, pdz_ww, pdz_ww]
  linear_combination (C.psii a 0 * (C.grw 0 0 * C.psi 0 b + C.grw 0 1 * C.psi 1 b) +
      C.psii a 1 * (C.grw 1 0 * C.psi 0 b + C.grw 1 1 * C.psi 1 b)) * C.Λ_mul_inv

/-- `v̂` does not depend on `θ`. -/
theorem pd3_vh (a : Fin 2) : pd 3 (C.vh a) = 0 := by
  have h : (3 : Fin 4) ≠ 0 := by decide
  have h1 : ∀ i, pd 3 (C.ww i) = 0 := by
    intro i
    fin_cases i
    · change pd 3 (-C.EE [2] - (C.DD 0 0 * C.xx 0 + C.DD 0 1 * C.xx 1)) = 0
      simp [pd3_EE, pd3_xx, pd_DD_ne C h]
    · change pd 3 (C.EE [1] - (C.DD 1 0 * C.xx 0 + C.DD 1 1 * C.xx 1)) = 0
      simp [pd3_EE, pd3_xx, pd_DD_ne C h]
  rw [vh, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_psii_ne C h, pd_psii_ne C h, h1, h1]
  ring

theorem xx_zero (i : Fin 2) {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) : C.xx i p = 0 := by
  change C.Λ⁻¹ * (C.Ψ i 0 (p 0) * p 1 + C.Ψ i 1 (p 0) * p 2) = 0
  rw [h1, h2]; ring

theorem gx_zero {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) : (fun i => C.gx i p) = org (p 0) := by
  ext i; fin_cases i
  · rfl
  · exact C.xx_zero 0 h1 h2
  · exact C.xx_zero 1 h1 h2

theorem EE_zero (w : List (Fin 3)) {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) :
    C.EE w p = pdw w C.φ (org (p 0)) := by
  rw [EE, subst_apply, C.gx_zero h1 h2]

theorem ww_zero (i : Fin 2) {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) : C.ww i p = 0 := by
  obtain ⟨e1, e2⟩ := pd_org_of_even C.pump.even (p 0)
  fin_cases i
  · change -(C.EE [2] p) - (C.DD 0 0 p * C.xx 0 p + C.DD 0 1 p * C.xx 1 p) = 0
    rw [C.xx_zero 0 h1 h2, C.xx_zero 1 h1 h2, C.EE_zero _ h1 h2, pdw_singleton, e2]; ring
  · change C.EE [1] p - (C.DD 1 0 p * C.xx 0 p + C.DD 1 1 p * C.xx 1 p) = 0
    rw [C.xx_zero 0 h1 h2, C.xx_zero 1 h1 h2, C.EE_zero _ h1 h2, pdw_singleton, e1]; ring

theorem vh_zero (a : Fin 2) {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) : C.vh a p = 0 := by
  change C.Λ * (C.psii a 0 p * C.ww 0 p + C.psii a 1 p * C.ww 1 p) = 0
  rw [C.ww_zero 0 h1 h2, C.ww_zero 1 h1 h2]; ring

theorem grw_zero (i j : Fin 2) {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) : C.grw i j p = 0 := by
  fin_cases i <;> fin_cases j
  · change -(C.EE [1, 2] p) - Dmat C.φ 0 0 (p 0) = 0
    rw [C.EE_zero _ h1 h2]
    change -(pd 1 (pd 2 C.φ) (org (p 0))) - -(pd 1 (pd 2 C.φ) (org (p 0))) = 0
    ring
  · change -(C.EE [2, 2] p) - Dmat C.φ 0 1 (p 0) = 0
    rw [C.EE_zero _ h1 h2]
    change -(pd 2 (pd 2 C.φ) (org (p 0))) - -(pd 2 (pd 2 C.φ) (org (p 0))) = 0
    ring
  · change C.EE [1, 1] p - Dmat C.φ 1 0 (p 0) = 0
    rw [C.EE_zero _ h1 h2]
    change pd 1 (pd 1 C.φ) (org (p 0)) - pd 1 (pd 1 C.φ) (org (p 0)) = 0
    ring
  · change C.EE [2, 1] p - Dmat C.φ 1 1 (p 0) = 0
    rw [C.EE_zero _ h1 h2]
    change pd 2 (pd 1 C.φ) (org (p 0)) - pd 1 (pd 2 C.φ) (org (p 0)) = 0
    rw [pd_comm 2 1]; ring

theorem pdz_vh_zero (b a : Fin 2) {p : Pt 4} (h1 : p 1 = 0) (h2 : p 2 = 0) :
    pd (zi b) (C.vh a) p = 0 := by
  rw [pdz_vh]
  simp only [coe_add, coe_mul, Pi.add_apply, Pi.mul_apply, C.grw_zero _ _ h1 h2]
  ring

/-! ### Parity -/

/-- The reflection `(t, z, θ) ↦ (t, -z, -θ)`. -/
def refl4 (p : Pt 4) : Pt 4 := ![p 0, -p 1, -p 2, -p 3]

theorem xx_refl (i : Fin 2) (p : Pt 4) : C.xx i (refl4 p) = -C.xx i p := by
  change C.Λ⁻¹ * (C.Ψ i 0 (p 0) * -p 1 + C.Ψ i 1 (p 0) * -p 2) =
    -(C.Λ⁻¹ * (C.Ψ i 0 (p 0) * p 1 + C.Ψ i 1 (p 0) * p 2))
  ring

end Config

/-- The derivatives in `x` of an even function are odd. -/
theorem pd_even_refl {φ : SF3 ℝ} (h : EvenX φ) (i : Fin 3) (hi : i ≠ 0) (t x y : ℝ) :
    pd i φ ![t, -x, -y] = -pd i φ ![t, x, y] := by
  -- compare with the function `φ(t, -x)`
  set R : Fin 3 → SF3 ℝ := ![X 0, -X 1, -X 2] with hR
  have h1 : subst R φ = φ := by
    ext p
    have e : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
    have e2 : (fun i => R i p) = ![p 0, -p 1, -p 2] := by ext i; fin_cases i <;> rfl
    rw [subst_apply, e2, h (p 0) (p 1) (p 2), ← e]
  have h2 : pd i (subst R φ) ![t, x, y] = pd i φ ![t, x, y] := by rw [h1]
  rw [pd_subst, Fin.sum_univ_three] at h2
  have e2 : (fun i => R i ![t, x, y]) = ![t, -x, -y] := by ext i; fin_cases i <;> rfl
  have hr : R 0 = X 0 ∧ R 1 = -X 1 ∧ R 2 = -X 2 := ⟨rfl, rfl, rfl⟩
  simp only [hr.1, hr.2.1, hr.2.2, map_neg, ofReal_real, coe_add, coe_mul, coe_neg, Pi.add_apply,
    Pi.mul_apply, Pi.neg_apply, subst_apply, e2, pd_X] at h2
  fin_cases i
  · exact absurd rfl hi
  · simp at h2
    change pd 1 φ ![t, -x, -y] = -pd 1 φ ![t, x, y]
    linarith
  · simp at h2
    change pd 2 φ ![t, -x, -y] = -pd 2 φ ![t, x, y]
    linarith

namespace Config

variable {k : ℕ} (C : Config k)

theorem vh_refl (a : Fin 2) (p : Pt 4) : C.vh a (refl4 p) = -C.vh a p := by
  have hE : ∀ i : Fin 3, i ≠ 0 → C.EE [i] (refl4 p) = -C.EE [i] p := by
    intro i hi
    rw [EE, subst_apply, subst_apply, pdw_singleton]
    have e1 : (fun j => C.gx j (refl4 p)) = ![p 0, -C.xx 0 p, -C.xx 1 p] := by
      ext j; fin_cases j
      · rfl
      · exact C.xx_refl 0 p
      · exact C.xx_refl 1 p
    have e2 : (fun j => C.gx j p) = ![p 0, C.xx 0 p, C.xx 1 p] := by ext j; fin_cases j <;> rfl
    rw [e1, e2]
    exact pd_even_refl C.pump.even i hi _ _ _
  have hw : ∀ i, C.ww i (refl4 p) = -C.ww i p := by
    intro i
    fin_cases i
    · change -(C.EE [2] (refl4 p)) - (C.DD 0 0 (refl4 p) * C.xx 0 (refl4 p) +
        C.DD 0 1 (refl4 p) * C.xx 1 (refl4 p)) = -(-(C.EE [2] p) - (C.DD 0 0 p * C.xx 0 p +
        C.DD 0 1 p * C.xx 1 p))
      rw [hE 2 (by decide), xx_refl, xx_refl]
      change - -(C.EE [2] p) - (C.DD 0 0 p * -C.xx 0 p + C.DD 0 1 p * -C.xx 1 p) = _
      ring
    · change C.EE [1] (refl4 p) - (C.DD 1 0 (refl4 p) * C.xx 0 (refl4 p) +
        C.DD 1 1 (refl4 p) * C.xx 1 (refl4 p)) = -(C.EE [1] p - (C.DD 1 0 p * C.xx 0 p +
        C.DD 1 1 p * C.xx 1 p))
      rw [hE 1 (by decide), xx_refl, xx_refl]
      change -(C.EE [1] p) - (C.DD 1 0 p * -C.xx 0 p + C.DD 1 1 p * -C.xx 1 p) = _
      ring
  have hp : ∀ j, C.psii a j (refl4 p) = C.psii a j p := by
    intro j; fin_cases a <;> fin_cases j <;> rfl
  change C.Λ * (C.psii a 0 (refl4 p) * C.ww 0 (refl4 p) + C.psii a 1 (refl4 p) * C.ww 1 (refl4 p)) =
    -(C.Λ * (C.psii a 0 p * C.ww 0 p + C.psii a 1 p * C.ww 1 p))
  rw [hw, hw, hp, hp]; ring

end Config

/-! ### The size of `v̂` -/

section Classes

variable {k : ℕ} {s : ℕ}

theorem isO_pdz_EE (b : Fin 2) (w : List (Fin 3)) :
    IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => pd (zi b) (C.EE w)) (Wt (-1) one1) :=
  (isO_Λinv.coef_mul (((isO_EE (1 :: w) ⟨1, by simp, by decide⟩).coef_mul (isO_psi 0 b) le_rfl).add
    ((isO_EE (2 :: w) ⟨2, by simp, by decide⟩).coef_mul (isO_psi 1 b) le_rfl)) (by norm_num)).congr'
      fun C => (C.pdz_EE b w).symm

theorem isO_pdz_grw (b i j : Fin 2) :
    IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => pd (zi b) (C.grw i j)) (Wt (-1) one1) := by
  have hb := zi_ne_zero b
  have h1 := fun w => isO_pdz_EE (k := k) (s := s) b w
  fin_cases i <;> fin_cases j
  · exact (h1 [1, 2]).neg.congr' fun C => by
      change _ = pd (zi b) (-C.EE [1, 2] - C.DD 0 0)
      rw [map_sub, map_neg, Config.pd_DD_ne C hb, sub_zero]
  · exact (h1 [2, 2]).neg.congr' fun C => by
      change _ = pd (zi b) (-C.EE [2, 2] - C.DD 0 1)
      rw [map_sub, map_neg, Config.pd_DD_ne C hb, sub_zero]
  · exact (h1 [1, 1]).congr' fun C => by
      change _ = pd (zi b) (C.EE [1, 1] - C.DD 1 0)
      rw [map_sub, Config.pd_DD_ne C hb, sub_zero]
  · exact (h1 [2, 1]).congr' fun C => by
      change _ = pd (zi b) (C.EE [2, 1] - C.DD 1 1)
      rw [map_sub, Config.pd_DD_ne C hb, sub_zero]

/-- The second derivatives of `v̂` in `z` are `O(Λ⁻¹)`. -/
theorem isO_pdz_pdz_vh (c b a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
    (fun C => pd (zi c) (pd (zi b) (C.vh a))) (Wt (-1) one1) := by
  have hc := zi_ne_zero c
  have g := fun i j => (isO_pdz_grw (k := k) (s := s) c i j).mul_coef (isO_psi j b) (d := -1)
    (by norm_num)
  have h1 := ((isO_psii (k := k) (s := s + 1) a 0).coef_mul ((g 0 0).add (g 0 1)) (d := -1)
    (by norm_num)).add ((isO_psii a 1).coef_mul ((g 1 0).add (g 1 1)) (d := -1) (by norm_num))
  refine h1.congr' fun C => ?_
  rw [Config.pdz_vh]
  simp only [map_add, pd_mul, Config.pd_psii_ne C hc, Config.pd_psi_ne C hc]
  ring

/-- **Lemma 4.2:** `v̂ = O(Λ⁻¹)`. -/
theorem isO_vh (a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => C.vh a)
    (Wt (-1) one1) := by
  have h1 : ∀ b : Fin 2, IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => pd (zi b) (C.vh a))
      (Wt (-1) one1) := fun b =>
    IsO.of_vanish' (fun C p h1 h2 => C.pdz_vh_zero b a h1 h2) (isO_pdz_pdz_vh 0 b a)
      (isO_pdz_pdz_vh 1 b a)
  exact IsO.of_vanish' (fun C p h1 h2 => C.vh_zero a h1 h2) (h1 0) (h1 1)

/-! ### Lemma 4.3: the straightened labels -/

namespace Config

variable (C : Config k)

/-- The transport `v̂ · ∇_z F` of a real function. -/
def adz (F : SF (Pt 4) ℝ) : SF (Pt 4) ℝ := C.vh 0 * pd 1 F + C.vh 1 * pd 2 F

/-- The Picard iterates `Y_a^{(i)}`. -/
def Yit (a : Fin 2) : ℕ → SF (Pt 4) ℝ
  | 0 => X (zi a)
  | i + 1 => X (zi a) - prim 0 C.tB (C.adz (Yit a i))

theorem Yit_zero (a : Fin 2) : C.Yit a 0 = X (zi a) := rfl
theorem Yit_succ (a : Fin 2) (i : ℕ) :
    C.Yit a (i + 1) = X (zi a) - prim 0 C.tB (C.adz (C.Yit a i)) := rfl

theorem exists_YY (a : Fin 2) : ∃ Y : SF (Pt 4) ℝ, Y = C.Yit a (qq k + 1) := ⟨_, rfl⟩

/-- The labels `Y_a = Y_a^{(q+1)}`. The definition hides the `q + 1` iterations: they are never unfolded. -/
def YY (a : Fin 2) : SF (Pt 4) ℝ := (C.exists_YY a).choose

theorem YY_eq (a : Fin 2) : C.YY a = C.Yit a (qq k + 1) := (C.exists_YY a).choose_spec

/-- The error `e_a = (∂ₜ + v̂·∇_z) Y_a`. -/
def ee (a : Fin 2) : SF (Pt 4) ℝ := pd 0 (C.YY a) + C.adz (C.YY a)

theorem prim_zero_fn (c : ℝ) : prim 0 c (0 : SF (Pt 4) ℝ) = 0 := by
  ext p; simp [prim_apply]

theorem pd3_Yit (a : Fin 2) (i : ℕ) : pd 3 (C.Yit a i) = 0 := by
  induction i with
  | zero => exact pd_X_ne (zi_ne_three a)
  | succ i ih =>
    rw [Yit, map_sub, pd_X_ne (zi_ne_three a), pd_prim_ne (by decide)]
    have : pd 3 (C.adz (C.Yit a i)) = 0 := by
      rw [adz, map_add, pd_mul, pd_mul, pd3_vh, pd3_vh, pd_comm 3 1, pd_comm 3 2, ih]
      simp
    rw [this, prim_zero_fn, sub_zero]

theorem pd3_YY (a : Fin 2) : pd 3 (C.YY a) = 0 := by rw [YY_eq]; exact C.pd3_Yit a _

theorem pd0_Yit_succ (a : Fin 2) (i : ℕ) : pd 0 (C.Yit a (i + 1)) = -C.adz (C.Yit a i) := by
  rw [Yit, map_sub, pd_prim_self, pd_X_ne (zi_ne_zero a), zero_sub]

theorem adz_sub (F G : SF (Pt 4) ℝ) : C.adz (F - G) = C.adz F - C.adz G := by
  simp only [adz, map_sub]; ring

theorem ee_eq (a : Fin 2) : C.ee a = C.adz (C.Yit a (qq k + 1) - C.Yit a (qq k)) := by
  rw [ee, YY_eq, pd0_Yit_succ, adz_sub]; ring

/-- `Y_a(t_B, z) = z_a`. -/
theorem Yit_tB (a : Fin 2) (i : ℕ) {p : Pt 4} (hp : p 0 = C.tB) : C.Yit a i p = p (zi a) := by
  cases i with
  | zero => rfl
  | succ i => rw [Yit, coe_sub, Pi.sub_apply, prim_base _ hp, sub_zero, X_apply]

theorem YY_tB (a : Fin 2) {p : Pt 4} (hp : p 0 = C.tB) : C.YY a p = p (zi a) := by
  rw [YY_eq]; exact C.Yit_tB a _ hp

end Config

/-- The derivative of a function which is odd under the reflection. -/
theorem pd_refl_odd {F : SF (Pt 4) ℝ} (h : ∀ p, F (Config.refl4 p) = -F p) (b : Fin 2) (p : Pt 4) :
    pd (zi b) F (Config.refl4 p) = pd (zi b) F p := by
  set R : Fin 4 → SF (Pt 4) ℝ := ![X 0, -X 1, -X 2, -X 3] with hR
  have h1 : subst R F = -F := by
    ext q
    have e2 : (fun i => R i q) = Config.refl4 q := by ext i; fin_cases i <;> rfl
    rw [subst_apply, e2, h q]; rfl
  have h2 : pd (zi b) (subst R F) p = pd (zi b) (-F) p := by rw [h1]
  rw [pd_subst, Fin.sum_univ_four] at h2
  have e2 : (fun i => R i p) = Config.refl4 p := by ext i; fin_cases i <;> rfl
  have hr : R 0 = X 0 ∧ R 1 = -X 1 ∧ R 2 = -X 2 ∧ R 3 = -X 3 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, map_neg, ofReal_real, coe_add, coe_mul, coe_neg,
    Pi.add_apply, Pi.mul_apply, Pi.neg_apply, subst_apply, e2, pd_X] at h2
  fin_cases b
  · simp [zi] at h2
    change pd 1 F (Config.refl4 p) = pd 1 F p
    linarith
  · simp [zi] at h2
    change pd 2 F (Config.refl4 p) = pd 2 F p
    linarith

namespace Config

variable (C : Config k)

/-- The functions `Y_a` are odd in `z`. -/
theorem Yit_refl (a : Fin 2) (i : ℕ) (p : Pt 4) : C.Yit a i (refl4 p) = -C.Yit a i p := by
  induction i generalizing p with
  | zero => fin_cases a <;> rfl
  | succ i ih =>
    have h0 := fun b p => pd_refl_odd ih b p
    have hA : ∀ q, C.adz (C.Yit a i) (refl4 q) = -C.adz (C.Yit a i) q := by
      intro q
      change C.vh 0 (refl4 q) * pd (zi 0) (C.Yit a i) (refl4 q) +
        C.vh 1 (refl4 q) * pd (zi 1) (C.Yit a i) (refl4 q) =
        -(C.vh 0 q * pd (zi 0) (C.Yit a i) q + C.vh 1 q * pd (zi 1) (C.Yit a i) q)
      rw [h0, h0, vh_refl, vh_refl]; ring
    have e1 : ∀ x, Function.update (refl4 p) 0 x = refl4 (Function.update p 0 x) := by
      intro x; ext j; fin_cases j <;> simp [refl4]
    rw [Yit, coe_sub, Pi.sub_apply, Pi.sub_apply, prim_apply, prim_apply]
    simp only [e1, hA]
    rw [intervalIntegral.integral_neg]
    have e2 : (X (zi a) : SF (Pt 4) ℝ) (refl4 p) = -(X (zi a) : SF (Pt 4) ℝ) p := by
      fin_cases a <;> rfl
    rw [e2]
    change -_ - -(∫ x in C.tB..p 0, _) = _
    ring

theorem YY_refl (a : Fin 2) (p : Pt 4) : C.YY a (refl4 p) = -C.YY a p := by
  rw [YY_eq]; exact C.Yit_refl a _ p

/-- The time `t_B` is in the interval `(t_a, t_b)`, as well as all the times of the pulses. -/
theorem τ_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * C.N) : C.τ i ≤ C.τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    have h1 := C.lin.gap j (by have : C.N = NN k C.Q₁ C.c := rfl; omega)
    have h2 : 0 < 1 / C.L := by have := C.L_pos; positivity
    linarith [ih (by omega)]

theorem invL_pos : 0 < 1 / C.L := by have := C.L_pos; positivity

theorem ta_lt_τ0 : C.ta + 1 / C.L ≤ C.τ 0 := C.lin.gap_a

theorem tB_lt_tb : C.tB + 1 / C.L ≤ C.tb := C.lin.gap_b

theorem τ_mem_Ia {j : ℕ} (hj : j ≤ 2 * C.N) : C.τ j ∈ C.Ia := by
  have h1 := C.τ_mono (Nat.zero_le j) hj
  have h2 := C.τ_mono hj le_rfl
  have h3 := C.ta_lt_τ0
  have h4 := C.tB_lt_tb
  have h5 := C.invL_pos
  exact ⟨by linarith, by have : C.τ (2 * C.N) = C.tB := rfl; linarith⟩

theorem tB_mem_Ia : C.tB ∈ C.Ia := C.τ_mem_Ia le_rfl

theorem length_Ia {t t' : ℝ} (h : t ∈ C.Ia) (h' : t' ∈ C.Ia) : |t - t'| ≤ 4 * C.N + 6 := by
  have h1 := C.lin.length
  have h2 : (NN k C.Q₁ C.c : ℝ) = C.N := rfl
  rw [abs_le]; constructor <;> linarith [h.1, h.2, h'.1, h'.2]

end Config

/-- (E2): eventually `4N + 6 ≤ L`. -/
theorem ev_length_le : ∀ᶠ C in ev k, (4 * C.N + 6 : ℝ) ≤ C.L :=
  ev_L fun Q₁ c => 4 * (NN k Q₁ c : ℝ) + 6

/-- Primitives in time from `t_B`, on the interval `(t_a, t_b)`. -/
theorem IsO.primB {𝕜 : Type*} [RCLike 𝕜] {F : Fam k 4 𝕜} {a : ℤ}
    (h : IsO (fr4 (fun C : Config k => C.Ia) s) F (Wt a one1)) :
    IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => SF.prim 0 C.tB (F C)) (Wt a one1) := by
  refine h.prim0 (Eventually.of_forall fun C => ⟨ordConnected_Ioo, C.tB_mem_Ia⟩) ⟨1, ?_⟩
    fun _ _ _ => rfl
  filter_upwards [ev_length_le] with C hC t ht
  rw [pow_one]
  exact (C.length_Ia ht C.tB_mem_Ia).trans hC

theorem isO_adz {F : Fam k 4 ℝ} {a : ℤ} {b : ℤ}
    (h : IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) F (Wt a one1)) (hab : a - 1 ≤ b) :
    IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => C.adz (F C)) (Wt b one1) :=
  ((isO_vh 0).coef_mul (h.pdz (by decide)) (by linarith)).add
    ((isO_vh 1).coef_mul (h.pdz (by decide)) (by linarith))

theorem isO_X_zi (a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s)
    (fun _ => (X (zi a) : SF (Pt 4) ℝ)) (Wt 0 one1) := isO_z (zi_cases a)

theorem isO_Yit_sub (a : Fin 2) (i : ℕ) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
    (fun C => C.Yit a (i + 1) - C.Yit a i) (Wt (-(i : ℤ) - 1) one1) := by
  induction i with
  | zero =>
    have h1 := (isO_adz (s := s) (isO_X_zi (k := k) (s := s + 1) a) (b := -1) (by norm_num)).primB.neg
    refine (h1.of_eq (by norm_num)).congr' fun C => ?_
    rw [Config.Yit_succ, Config.Yit_zero]; ring
  | succ i ih =>
    have h1 := (isO_adz ih (b := -((i + 1 : ℕ) : ℤ) - 1) (by push_cast; linarith)).primB.neg
    refine h1.congr' fun C => ?_
    rw [Config.adz_sub, sub_eq_add_neg, prim_add, prim_neg]
    linear_combination C.Yit_succ a i - C.Yit_succ a (i + 1)

/-- **Lemma 4.3:** `Y_a - z_a = O(Λ⁻¹)`. -/
theorem isO_YY_sub (a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
    (fun C => C.YY a - X (zi a)) (Wt (-1) one1) := by
  have key : ∀ i : ℕ, IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
      (fun C => C.Yit a i - X (zi a)) (Wt (-1) one1) := by
    intro i
    induction i with
    | zero =>
      refine (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)).congr' fun C => ?_
      rw [Config.Yit, sub_self]
    | succ i ih =>
      refine (((isO_Yit_sub a i).up (by omega)).add ih).congr' fun C => ?_
      ring
  exact (key (qq k + 1)).congr' fun C => by rw [Config.YY_eq]

theorem isO_YY (a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
    (fun C => C.YY a) (Wt 0 one1) :=
  (((isO_YY_sub a).up (by norm_num)).add (isO_X_zi a)).congr' fun C => by ring

/-- **Lemma 4.3:** `e_a = O(Λ^{-q-2})`. -/
theorem isO_ee (a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
    (fun C => C.ee a) (Wt (-(qq k : ℤ) - 2) one1) :=
  (isO_adz (isO_Yit_sub a (qq k)) (by linarith)).congr' fun C => (C.ee_eq a).symm

/-- **Lemma 4.3:** `ν e_a = O(Λ⁻³)`. -/
theorem isO_ν_ee (a : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
    (fun C => const C.ν * C.ee a) (Wt (-3) one1) := by
  refine (isO_ee a).const_wt (a := (qq k : ℤ) - 1) ⟨0, Eventually.of_forall fun C => ?_⟩ (by linarith)
  have h := qq_ge k
  rw [pow_zero, one_mul, Real.norm_of_nonneg C.ν_pos.le, C.ν_eq, ← zpow_natCast]
  exact le_of_eq (by congr 1; omega)

end Classes

end MHD
