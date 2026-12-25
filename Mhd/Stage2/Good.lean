/-
The proof of Proposition 8.7 of the paper: the correction of one component with `ℓ > 0`.
-/
import Mhd.Stage2.BaseFam

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### The exponents (8.13) -/

/-- The exponents `𝖺_j` of the components. -/
def ea (j : ℕ) : ℤ := if Odd j then 32 else 24
/-- The exponents `𝖻_j` of the residuals. -/
def eb (j : ℕ) : ℤ := if j = 1 then -34 else if Odd j then 0 else 8
/-- The exponents of the class `𝖷(a)`. -/
def exX (a : ℤ) : ℕ × ℤ → ℤ := fun i => a + ea i.1
/-- The exponents of the class `𝖸(a)`. -/
def exY (a : ℤ) : ℕ × ℤ → ℤ := fun i => 200 + a + eb i.1

/-- The set of indices `𝒥`, without the base flow. -/
def PJ (i : ℕ × ℤ) : Prop := 1 ≤ i.1 ∧ |i.2| ≤ i.1 ∧ Even ((i.1 : ℤ) - i.2)

theorem PJ.add {i i' : ℕ × ℤ} (h : PJ i) (h' : PJ i') : PJ (i + i') := by
  refine ⟨?_, ?_, ?_⟩
  · change 1 ≤ i.1 + i'.1; have := h.1; omega
  · change |i.2 + i'.2| ≤ ((i.1 + i'.1 : ℕ) : ℤ)
    push_cast; exact (abs_add_le _ _).trans (add_le_add h.2.1 h'.2.1)
  · change Even (((i.1 + i'.1 : ℕ) : ℤ) - (i.2 + i'.2))
    have := h.2.2.add h'.2.2
    have e : ((i.1 + i'.1 : ℕ) : ℤ) - (i.2 + i'.2) = ((i.1 : ℤ) - i.2) + ((i'.1 : ℤ) - i'.2) := by push_cast; ring
    rw [e]; exact this

theorem PJ.zero {i : ℕ × ℤ} (h : PJ i) (h0 : i.2 = 0) : ea i.1 = 24 ∧ eb i.1 = 8 := by
  have h1 := h.2.2
  rw [h0, sub_zero] at h1
  have h2 : Even i.1 := by exact_mod_cast h1
  have h3 : ¬ Odd i.1 := Nat.not_odd_iff_even.2 h2
  have h4 : i.1 ≠ 1 := fun h => h3 (by rw [h]; exact odd_one)
  exact ⟨by rw [ea, ite_eq_right h3], by rw [eb, ite_eq_right h4, ite_eq_right h3]⟩

theorem ea_mem (j : ℕ) : 24 ≤ ea j ∧ ea j ≤ 32 := by rw [ea]; split_ifs <;> norm_num
theorem eb_mem (j : ℕ) : -34 ≤ eb j ∧ eb j ≤ 8 := by rw [eb]; split_ifs <;> norm_num

/-- The costs of Lemma 8.4 are compatible with the table (8.13). -/
theorem cost_le {j ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : PJ (j, (ℓ : ℤ))) : eb j + cst j ℓ ≤ ea j := by
  have h1 : ℓ ≤ j := by
    have := h.2.1
    change |(ℓ : ℤ)| ≤ (j : ℤ) at this
    rw [abs_of_nonneg (by positivity)] at this
    exact_mod_cast this
  rw [cst]
  split_ifs with h2 h3
  · rw [h2, eb, ea, ite_eq_left rfl, ite_eq_left odd_one]; norm_num
  · have h4 : Odd j := by
      have h5 := h.2.2
      change Even ((j : ℤ) - (ℓ : ℤ)) at h5
      rw [h3] at h5
      obtain ⟨m, hm⟩ := h5
      refine ⟨m.toNat, ?_⟩
      omega
    rw [eb, ea, ite_eq_right h2, ite_eq_left h4, ite_eq_left h4]; norm_num
  · have := ea_mem j
    have := eb_mem j
    linarith

theorem conj_rfl4 (F : Prof) : SF.conj (rfl4 F) = rfl4 (SF.conj F) := rfl
theorem conj_conj' (F : Prof) : SF.conj (SF.conj F) = F := by
  ext p; rw [conj_apply, conj_apply, RCLike.conj_conj]

section Good

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ}

/-- **The correction of one component with `ℓ ≥ 1`.** -/
theorem exists_good (hS : Stage1 n A0 A Z) {a : ℤ} {j ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hj : PJ (j, (ℓ : ℤ)))
    {S : Fam k 4 ℂ} (hR : RingF (exY a (j, (ℓ : ℤ))) S)
    (hsym : ∀ᶠ C in ev k, SF.conj (rfl4 (S C)) = S C) :
    ∃ ξ : Fam k 4 ℂ, WaveF (exX a (j, (ℓ : ℤ))) ξ ∧ (∀ C, SF.conj (rfl4 (ξ C)) = ξ C) ∧
      RingF (exY (a - 1) (j, (ℓ : ℤ))) (fun C => S C + C.LZl (Z C) (j, (ℓ : ℤ)) (ξ C)) := by
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by omega
  have hjl : ℓ ≤ j := by
    have := hj.2.1
    change |(ℓ : ℤ)| ≤ (j : ℤ) at this
    rw [abs_of_nonneg (by positivity)] at this
    exact_mod_cast this
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := hR
  -- the source
  set s' : Fam k 4 ℂ := fun C => const (((-(1 / 2) * C.Γ⁻¹ : ℝ)) : ℂ) * s C with hs'
  have hcst : IsO F2 (fun C : Config k => (const (((-(1 / 2) * C.Γ⁻¹ : ℝ)) : ℂ) : Prof)) (Wt (-200) one1) := by
    refine ((isO_numeral (𝓕 := F2) ((-(1 / 2) : ℝ) : ℂ)).coef_mul isO_Γinv (d := -200) (by norm_num)).congr'
      fun C => ?_
    rw [← map_mul]; congr 1; push_cast; ring
  have hsrc : LineSrc (a + eb j) s' := by
    refine ⟨fun C => (h1 C).mul_left _, fun C => (h2 C).mul_left _, ?_, hcst.coef_mul h4 ?_⟩
    · filter_upwards [h3] with C a using a.mul_left _
    · change -200 + (200 + a + eb j) ≤ _; linarith
  obtain ⟨ζ, υ, s₁, hL⟩ := exists_line hsrc hℓ hjl
  have c1 := cst_le j ℓ
  have hlin := linmodel hS hL hsrc.supT hℓ (d := exY (a - 1) (j, (ℓ : ℤ)))
    (by change a + eb j + 182 ≤ 200 + (a - 1) + eb j; linarith)
    (by change a + eb j + cst j ℓ + 51 ≤ 200 + (a - 1) + eb j; linarith)
  set ξ₀ : Fam k 4 ℂ := fun C => per C.P (ζ C) with hξ₀
  have w0 : WaveF (exX a (j, (ℓ : ℤ))) ξ₀ := by
    refine ⟨ζ, hL.supT, hL.supZ, hL.cl.up ?_, hL.van, fun _ => rfl⟩
    change a + eb j + cst j ℓ ≤ a + ea j
    linarith [cost_le hℓ hj]
  -- half of the source
  have r0 : RingF (exY (a - 1) (j, (ℓ : ℤ))) (fun C => const (1 / 2) * S C + C.LZl (Z C) (j, (ℓ : ℤ)) (ξ₀ C)) := by
    refine (hlin.negl (h5.mul_left (isO_numeral (1 / 2 : ℂ)))).congr' fun C => ?_
    have hΓ : ((C.Γ : ℝ) : ℂ) * (((C.Γ⁻¹ : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ C.Γ_pos.ne', Complex.ofReal_one]
    have e1 : const ((C.Γ : ℝ) : ℂ) * per C.P (s' C) = const (-(1 / 2)) * per C.P (s C) := by
      rw [hs', ← per_mul_per (Slow.const _).perT (perOK5 C (h1 C)), ← mul_assoc, ← map_mul]
      congr 2
      push_cast
      push_cast at hΓ
      linear_combination (-(1 / 2)) * hΓ
    have e2 : (const (-(1 / 2)) : Prof) = -const (1 / 2) := map_neg _ _
    rw [e1, e2]; ring
  have r1 := r0.rfl4.conj
  refine ⟨fun C => ξ₀ C + SF.conj (rfl4 (ξ₀ C)), w0.add w0.rfl4.conj, fun C => ?_, (r0.add r1).congr ?_⟩
  · rw [map_add, map_add, ← conj_rfl4 (rfl4 (ξ₀ C)), rfl4_rfl4, conj_conj', add_comm]
  · filter_upwards [hsym] with C hC p _
    refine Eventually.of_forall fun q => congrArg (fun F : Prof => F q) ?_
    have z0 := w0.supZ C
    have e1 := Config.LZl_rfl4 (C := C) (hS.sym.rflZ C) (hS.inX.supZ C) (hS.inX.perZ C) (j, (ℓ : ℤ)) z0
      (w0.perT C)
    have e2 := Config.LZl_conj (C := C) (hS.sym.conjZ C) (hS.inX.supZ C) (j, -(ℓ : ℤ)) z0.rfl4
    rw [e1] at e2
    have e3 : ((j, -(ℓ : ℤ)) : ℕ × ℤ).2 = -(ℓ : ℤ) := rfl
    have e4 : (((j, -(ℓ : ℤ)) : ℕ × ℤ).1, -((j, -(ℓ : ℤ)) : ℕ × ℤ).2) = (j, (ℓ : ℤ)) := by rw [e3, neg_neg]
    rw [e4] at e2
    have h6 : (const (1 / 2) : Prof) * S C + const (1 / 2) * S C = S C := by
      have e5 : (const (1 / 2) + const (1 / 2) : Prof) = 1 := by
        rw [← map_add]; norm_num
      rw [← add_mul, e5, one_mul]
    have e6 : SF.conj (rfl4 (const (1 / 2) * S C)) = const (1 / 2) * S C := by
      have e7 : rfl4 (const (1 / 2) : Prof) = const (1 / 2) := rfl
      have e8 : SF.conj (const (1 / 2) : Prof) = const (1 / 2) := by
        rw [conj_const]; congr 1; rw [map_div₀, map_one, map_ofNat]
      rw [map_mul, map_mul, e7, e8, hC]
    rw [Config.LZl_add (Z C) (j, (ℓ : ℤ)) z0 z0.rfl4.conj, e2, map_add rfl4, map_add SF.conj, e6]
    linear_combination h6

end Good

end MHD
