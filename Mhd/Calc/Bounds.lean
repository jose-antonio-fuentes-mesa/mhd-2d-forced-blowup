/-
Bounds for derivatives: conversion between words of partial derivatives and iterated Fréchet
derivatives, and bounds for functions with compact support.
-/
import Mhd.Calc.Coord

open scoped ContDiff

noncomputable section

namespace MHD

namespace SF

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The iterated derivative in the directions of basis vectors is a word of partial derivatives. -/
theorem iteratedFDeriv_single (F : SF (Pt n) 𝕜) {m : ℕ} (w : Fin m → Fin n) (x : Pt n) :
    iteratedFDeriv ℝ m (⇑F) x (fun i => Pi.single (w i) (1 : ℝ)) = pdw (List.ofFn w) F x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, pdw_cons, pd_eq, D_apply]
    have h1 : (Fin.tail fun i => (Pi.single (w i) (1 : ℝ) : Pt n)) =
        fun i => Pi.single (w i.succ) (1 : ℝ) := rfl
    rw [h1]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m (⇑F)) x :=
      (F.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)) x
    have h2 : (⇑(pdw (List.ofFn fun i => w i.succ) F)) =
        fun y => iteratedFDeriv ℝ m (⇑F) y (fun i => Pi.single (w i.succ) (1 : ℝ)) := by
      funext y; exact (ih _ y).symm
    rw [h2, fderiv_continuousMultilinear_apply_const_apply hd]

/-- The norm of the iterated derivative is bounded by the words of partial derivatives. -/
theorem norm_iteratedFDeriv_le (F : SF (Pt n) 𝕜) {m : ℕ} {x : Pt n} {C : ℝ}
    (h : ∀ w : List (Fin n), w.length = m → ‖pdw w F x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (⇑F) x‖ ≤ (n : ℝ) ^ m * C := by
  classical
  have hC : 0 ≤ C ∨ n = 0 ∧ m ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · left; subst hm; exact (norm_nonneg _).trans (h [] rfl)
      · right; exact ⟨hn, hm.ne'⟩
    · left
      exact (norm_nonneg _).trans (h (List.replicate m ⟨0, hn⟩) (by simp))
  refine ContinuousMultilinearMap.opNorm_le_bound ?_ fun v => ?_
  · rcases hC with hC | ⟨hn, hm⟩
    · positivity
    · simp [hn, hm]
  have hv : ∀ i, v i = ∑ j, v i j • (Pi.single j (1 : ℝ) : Pt n) := by
    intro i; ext l; simp [Finset.sum_apply, Pi.single_apply]
  have e1 : iteratedFDeriv ℝ m (⇑F) x v =
      ∑ w : Fin m → Fin n, (∏ i, v i (w i)) • pdw (List.ofFn w) F x := by
    conv_lhs => rw [show v = fun i => ∑ j, v i j • (Pi.single j (1 : ℝ) : Pt n) from funext hv]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, iteratedFDeriv_single]
  rw [e1]
  calc ‖∑ w : Fin m → Fin n, (∏ i, v i (w i)) • pdw (List.ofFn w) F x‖
      ≤ ∑ w : Fin m → Fin n, ‖(∏ i, v i (w i)) • pdw (List.ofFn w) F x‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin m → Fin n, (∏ i, ‖v i‖) * C := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [norm_smul, norm_prod]
        refine mul_le_mul ?_ (h _ (by simp)) (norm_nonneg _)
          (Finset.prod_nonneg fun i _ => norm_nonneg _)
        gcongr with i _
        exact norm_le_pi_norm (v i) (w i)
    _ = (n : ℝ) ^ m * C * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-- Words of a given length are finitely many. -/
theorem finite_words (n m : ℕ) : {w : List (Fin n) | w.length = m}.Finite :=
  List.finite_length_eq _ _

/-- Bounds that depend on the word can be replaced by bounds that depend on its length. -/
theorem exists_length_bound {P : List (Fin n) → ℝ → Prop} (h : ∀ w, ∃ C, P w C)
    (hm : ∀ w C C', C ≤ C' → P w C → P w C') : ∃ A : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧ ∀ w, P w (A w.length) := by
  classical
  choose C hC using h
  refine ⟨fun j => 1 + ∑ w ∈ (finite_words n j).toFinset, |C w|, fun j => ?_, fun w => ?_⟩
  · have : 0 ≤ ∑ w ∈ (finite_words n j).toFinset, |C w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · refine hm w (C w) _ ?_ (hC w)
    have h1 : |C w| ≤ ∑ w' ∈ (finite_words n w.length).toFinset, |C w'| :=
      Finset.single_le_sum (f := fun w' => |C w'|) (fun _ _ => abs_nonneg _) (by simp)
    linarith [le_abs_self (C w)]

theorem hasCompactSupport_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : SF E 𝕜}
    (h : HasCompactSupport (⇑F)) (v : E) : HasCompactSupport (⇑(D v F)) := by
  have h1 := h.fderiv (𝕜 := ℝ)
  exact h1.comp_left (g := fun L : E →L[ℝ] 𝕜 => L v) rfl

theorem hasCompactSupport_pdw {F : SF (Pt n) 𝕜} (h : HasCompactSupport (⇑F)) (w : List (Fin n)) :
    HasCompactSupport (⇑(pdw w F)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact hasCompactSupport_D ih _

/-- The derivatives of a smooth function with compact support are bounded. -/
theorem exists_bound_of_hasCompactSupport {F : SF (Pt n) 𝕜} (h : HasCompactSupport (⇑F)) :
    ∃ A : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧ ∀ (w : List (Fin n)) (x : Pt n), ‖pdw w F x‖ ≤ A w.length := by
  refine exists_length_bound (P := fun w C => ∀ x : Pt n, ‖pdw w F x‖ ≤ C) (fun w => ?_)
    fun w C C' hCC' h x => (h x).trans hCC'
  exact (hasCompactSupport_pdw h w).exists_bound_of_continuous (pdw w F).continuous

end SF

end MHD
