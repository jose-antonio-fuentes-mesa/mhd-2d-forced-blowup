/-
Poisson's equation on the unit torus `(ℝ/ℤ)³` for the operator `∂₁² + ∂₂²`, which does not involve the
variable number `0` (a reparametrised time).  The solution is a Fourier series; the part of the right
hand side that does not depend on `(x₁, x₂)` cannot be solved and appears as the function `K`.
-/
import Mhd.Cascade.Periodic
import TauCeti.Analysis.Fourier.Torus.SecondOrderSymbol

open Set Real TauCeti.UnitAddTorus UnitAddTorus
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := by simp

/-- The matrix of the operator `-(∂₁² + ∂₂²)` in the variables `(x₀, x₁, x₂)`. -/
def matA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]

theorem symbol_matA (n : Fin 3 → ℤ) :
    matA.torusSecondOrderSymbol n = (2 * π) ^ 2 * ((n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2) := by
  rw [Matrix.torusSecondOrderSymbol_def, matA]
  simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  ring

theorem symbol_matA_eq_zero {n : Fin 3 → ℤ} (h : matA.torusSecondOrderSymbol n = 0) :
    n 1 = 0 ∧ n 2 = 0 := by
  rw [symbol_matA] at h
  have hp : (2 * π) ^ 2 ≠ 0 := by positivity
  have h2 := (mul_eq_zero.1 h).resolve_left hp
  have h3 : (n 1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (n 1 : ℝ), sq_nonneg (n 2 : ℝ)]
  have h4 : (n 2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (n 1 : ℝ), sq_nonneg (n 2 : ℝ)]
  constructor
  · exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 h3
  · exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 h4

theorem one_le_symbol_matA {n : Fin 3 → ℤ} (h : matA.torusSecondOrderSymbol n ≠ 0) :
    1 ≤ matA.torusSecondOrderSymbol n := by
  rw [symbol_matA] at h ⊢
  have h1 : (0 : ℤ) ≤ n 1 ^ 2 + n 2 ^ 2 := by positivity
  have h2 : n 1 ^ 2 + n 2 ^ 2 ≠ 0 := by
    intro h0
    apply h
    have : (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 = 0 := by exact_mod_cast h0
    rw [this, mul_zero]
  have h3 : (1 : ℤ) ≤ n 1 ^ 2 + n 2 ^ 2 := by omega
  have h4 : (1 : ℝ) ≤ (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by exact_mod_cast h3
  have h5 : (1 : ℝ) ≤ (2 * π) ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  nlinarith

/-- The lift to `ℝ³` of a smooth function on the torus. -/
def liftT (f : smoothFunctions (Fin 3)) : SF3 ℂ :=
  ⟨fun x => (f : UnitAddTorus (Fin 3) → ℂ) fun i => (x i : UnitAddCircle), mem_smoothFunctions.1 f.2⟩

theorem liftT_apply (f : smoothFunctions (Fin 3)) (x : Pt 3) :
    liftT f x = (f : UnitAddTorus (Fin 3) → ℂ) fun i => (x i : UnitAddCircle) := rfl

theorem lineDeriv_liftT (f : smoothFunctions (Fin 3)) (w : Pt 3) (x : Pt 3) :
    SF.D w (liftT f) x = lineDeriv (f : UnitAddTorus (Fin 3) → ℂ) w fun i => (x i : UnitAddCircle) := by
  rw [lineDeriv_coe]
  · rfl
  · exact (liftT f).differentiableAt x

theorem exists_poisson_unit (G : SF3 ℂ)
    (hG : ∀ m : Fin 3 → ℤ, Function.Periodic (⇑G) fun i => (m i : ℝ)) :
    ∃ H K : SF3 ℂ, (∀ m : Fin 3 → ℤ, Function.Periodic (⇑H) fun i => (m i : ℝ)) ∧
      lap H = G - K ∧ ∀ x y : Pt 3, x 0 = y 0 → K x = K y := by
  classical
  obtain ⟨g, -, hgG⟩ := exists_continuous_comp_coe_eq G.continuous hG
  have hg : g ∈ smoothFunctions (Fin 3) := by
    rw [mem_smoothFunctions]
    simpa only [hgG] using G.contDiff
  set σ : (Fin 3 → ℤ) → ℝ := fun n => matA.torusSecondOrderSymbol n with hσ
  set c : (Fin 3 → ℤ) → ℂ := fun n =>
    if σ n = 0 then 0 else -((σ n : ℂ)⁻¹) * mFourierCoeff g n with hc
  have hcb : ∀ n, ‖c n‖ ≤ 1 * ‖mFourierCoeff g n‖ := by
    intro n
    by_cases h : σ n = 0
    · simp [hc, h]
    · have h1 : 1 ≤ σ n := one_le_symbol_matA h
      simp only [hc, ite_eq_right h, norm_mul, norm_neg, norm_inv, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by linarith)]
      exact inv_le_one_of_one_le₀ h1
  set h : UnitAddTorus (Fin 3) → ℂ := fun z => ∑' n, c n • mFourier n z with hh
  have hhs : h ∈ smoothFunctions (Fin 3) := tsum_smul_mFourier_mem_smoothFunctions_of_norm_le hg hcb
  have hhc : ∀ n, mFourierCoeff h n = c n := mFourierCoeff_tsum_smul_mFourier_of_norm_le hg hcb
  have hop : matA.torusSecondOrderOperator h ∈ smoothFunctions (Fin 3) :=
    Matrix.torusSecondOrderOperator_mem_smoothFunctions _ hhs
  set k : UnitAddTorus (Fin 3) → ℂ := matA.torusSecondOrderOperator h + g with hk
  have hks : k ∈ smoothFunctions (Fin 3) := (smoothFunctions (Fin 3)).add_mem hop hg
  have hkc : ∀ n, σ n ≠ 0 → mFourierCoeff k n = 0 := by
    intro n hn
    rw [hk, mFourierCoeff_add (integrable_of_mem_smoothFunctions hop)
      (integrable_of_mem_smoothFunctions hg), Matrix.mFourierCoeff_torusSecondOrderOperator matA
        ((mem_smoothFunctions.1 hhs).of_le two_le_infty), hhc]
    simp only [hc, ite_eq_right hn]
    have : ((matA.torusSecondOrderSymbol n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
    simp [hσ]
  refine ⟨liftT ⟨h, hhs⟩, liftT ⟨k, hks⟩, fun m => periodic_comp_coe h m, ?_, ?_⟩
  · -- the equation
    ext x
    have h1 := matA.torusSecondOrderOperator_apply h (fun i => (x i : UnitAddCircle))
    have hd : ∀ i j : Fin 3, lineDeriv (lineDeriv h (Pi.single j 1)) (Pi.single i 1)
        (fun i => (x i : UnitAddCircle)) = SF.pd i (SF.pd j (liftT ⟨h, hhs⟩)) x := by
      intro i j
      have e1 : SF.pd j (liftT ⟨h, hhs⟩) =
          liftT ⟨lineDeriv h (Pi.single j 1), lineDeriv_mem_smoothFunctions hhs _⟩ := by
        ext y; exact lineDeriv_liftT ⟨h, hhs⟩ _ y
      rw [e1, pd_eq, lineDeriv_liftT]
    simp only [hd] at h1
    have h2 : liftT ⟨k, hks⟩ x = matA.torusSecondOrderOperator h (fun i => (x i : UnitAddCircle)) +
        G x := by rw [liftT_apply, ← hgG]; rfl
    rw [coe_sub, Pi.sub_apply, h2, h1]
    simp [Fin.sum_univ_three, matA, Matrix.diagonal_apply, lap]
  · -- `K` depends only on the variable number `0`
    intro x y hxy
    have hs := fun z => Pi.hasSum.1 (hasSum_mFourierCoeff_smul_mFourier hks) z
    rw [liftT_apply, liftT_apply]
    change k _ = k _
    rw [← (hs _).tsum_eq, ← (hs _).tsum_eq]
    refine tsum_congr fun n => ?_
    by_cases hn : σ n = 0
    · obtain ⟨n1, n2⟩ := symbol_matA_eq_zero hn
      simp [mFourier, Fin.prod_univ_three, n1, n2, hxy]
    · simp [hkc n hn]

end MHD
