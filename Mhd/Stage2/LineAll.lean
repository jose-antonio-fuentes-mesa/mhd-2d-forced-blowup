/-
Lemma 8.4 of the paper, all the components with positive wavenumber.
-/
import Mhd.Stage2.LineRes

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The cost `𝖼_{jℓ}` of Lemma 8.4. -/
def cst (j ℓ : ℕ) : ℤ := if j = 1 then 66 else if ℓ = 1 then 32 else 0

theorem cst_nonneg (j ℓ : ℕ) : 0 ≤ cst j ℓ := by rw [cst]; split_ifs <;> norm_num
theorem cst_le (j ℓ : ℕ) : cst j ℓ ≤ 66 := by rw [cst]; split_ifs <;> norm_num

theorem kmin_le_kmax' : 0 ≤ kmax := kmax_pos.le

/-- The inverse of the Wronskian if `ℓ ≥ 2`. -/
theorem isO_W_two (j : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ᶠ C : Config k in ev k, Fw (C.al (ℓ : ℤ)) (mup C j ℓ) ≠ 0) ∧
    IsO F2 (fun C : Config k => (const (((2 * Fw (C.al (ℓ : ℤ)) (mup C j ℓ))⁻¹ : ℝ) : ℂ) : Prof))
      (Wt 0 one1) := by
  have hK : 2 * kmin ≤ ℓ * kmax := by
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have := kmin_pos
    have := kmin_le_kmax
    gcongr
  obtain ⟨c, μ₄, hc, hμ₄, -, h⟩ := Fw_le_of_two (ℓ * kmax) hK
  have key : ∀ᶠ C : Config k in ev k, Fw (C.al (ℓ : ℤ)) (mup C j ℓ) ≤ -c := by
    filter_upwards [ev_mup_le (k := k) j ℓ hμ₄] with C h1
    refine h _ _ ?_ (al_le C ℓ) h1
    rw [al_nat]
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have := (k0_mem C).1
    have := kmin_pos
    gcongr
  refine ⟨?_, isO_const_wt ⟨1, ?_⟩⟩
  · filter_upwards [key] with C h1 h2
    rw [h2] at h1; linarith
  · filter_upwards [key, ev_const_le_L (k := k) c⁻¹] with C h1 h2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_mul, abs_two, abs_of_neg (by linarith), zpow_zero,
      mul_one, pow_one]
    exact (inv_anti₀ hc (by linarith)).trans h2

/-- The inverse of the Wronskian if `ℓ = 1`, `j ≥ 2`. -/
theorem isO_W_one {j : ℕ} (hj : 2 ≤ j) :
    (∀ᶠ C : Config k in ev k, Fw (C.al ((1 : ℕ) : ℤ)) (mup C j 1) ≠ 0) ∧
    IsO F2 (fun C : Config k => (const (((2 * Fw (C.al ((1 : ℕ) : ℤ)) (mup C j 1))⁻¹ : ℝ) : ℂ) : Prof))
      (Wt 32 one1) := by
  obtain ⟨c, μ₃, hc, hμ₃, -, h⟩ := Fw_le_resonant j hj
  have e : ∀ C : Config k, mup C j 1 = j * C.μ := fun C => by rw [mup]; simp
  have key : ∀ᶠ C : Config k in ev k, Fw (C.al ((1 : ℕ) : ℤ)) (mup C j 1) ≤ -(c * C.μ ^ 2) := by
    filter_upwards [ev_μ_le (k := k) hμ₃] with C h1
    rw [al_one, e]; exact h _ C.μ_pos h1
  refine ⟨?_, isO_const_wt ⟨1, ?_⟩⟩
  · filter_upwards [key] with C h1 h2
    rw [h2] at h1
    have : 0 < c * C.μ ^ 2 := mul_pos hc (pow_pos C.μ_pos 2)
    linarith
  · filter_upwards [key, ev_const_le_L (k := k) c⁻¹] with C h1 h2
    have hp : 0 < c * C.μ ^ 2 := mul_pos hc (pow_pos C.μ_pos 2)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_mul, abs_two, abs_of_neg (by linarith), pow_one]
    have h3 : (C.μ ^ 2)⁻¹ = C.Λ ^ (32 : ℤ) := by
      rw [C.μ_eq, inv_pow, inv_inv, ← pow_mul]; exact (zpow_natCast C.Λ 32).symm
    rw [← h3]
    calc _ ≤ (c * C.μ ^ 2)⁻¹ := inv_anti₀ hp (by linarith)
      _ = c⁻¹ * (C.μ ^ 2)⁻¹ := mul_inv _ _
      _ ≤ _ := by
        have : 0 < (C.μ ^ 2)⁻¹ := inv_pos.2 (pow_pos C.μ_pos 2)
        gcongr

/-- **Lemma 8.4.** -/
theorem exists_line {b : ℤ} {s : Fam k 4 ℂ} (hs : LineSrc b s) {j ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hj : ℓ ≤ j) :
    ∃ ζ υ s₁ : Fam k 4 ℂ, LineOut j ℓ b (b + cst j ℓ) s ζ υ s₁ := by
  rcases Nat.lt_or_ge 1 ℓ with h2 | h2
  · have hc : cst j ℓ = 0 := by rw [cst, ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨h3, h4⟩ := isO_W_two (k := k) j h2
    rw [hc]
    exact solver_nonresonant hs hℓ (by norm_num) le_rfl h3 h4
  · obtain rfl : ℓ = 1 := by omega
    rcases Nat.lt_or_ge 1 j with h3 | h3
    · have hc : cst j 1 = 32 := by rw [cst, ite_eq_right (by omega), ite_eq_left rfl]
      obtain ⟨h4, h5⟩ := isO_W_one (k := k) (j := j) h3
      rw [hc]
      exact solver_nonresonant hs le_rfl le_rfl (by norm_num) h4 h5
    · obtain rfl : j = 1 := by omega
      have hc : cst 1 1 = 66 := by rw [cst, ite_eq_left rfl]
      rw [hc]
      exact solver_resonant hs

end MHD
