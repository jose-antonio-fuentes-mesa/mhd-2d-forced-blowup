/-
Section 9.6 of the paper: the property (c), the new layer creates a new pump.
-/
import Mhd.Final.Rot

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem Λ_le_pw (C : Config k) {n : ℕ} (hn : 1 ≤ n) : C.Λ ≤ C.pw n := by
  have := C.pw_le (m := 1) (n := n) hn
  rwa [C.pw_eq 1, pow_one] at this

theorem L_le_Λ (C : Config k) : C.L ≤ C.Λ := by linarith [C.Λ_big, C.L_pos]

theorem pw_le_lam (C : Config k) {n : ℕ} (hn : n ≤ 2000) : C.pw n ≤ C.lam := by
  rw [C.lam_eq, ← C.pw_eq]; exact C.pw_le (hn.trans (qq_ge k))

theorem continuous_strainD (φ : SF3 ℝ) (Ω : ℝ) : Continuous (strainD φ Ω) := by
  have h1 : Continuous org := continuous_pi fun i => by
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  exact continuous_const.mul ((pd 2 (pd 2 φ)).continuous.comp h1)

/-- The square root of the strain. -/
theorem sqrt_ge {C : Config k} {d : ℝ} (h : C.L⁻¹ * C.r ≤ d) : C.L⁻¹ * (C.pw 14)⁻¹ ≤ √d := by
  have hL := inv_pos.2 C.L_pos
  have hL1 : C.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ C.one_le_L
  have p := inv_pos.2 (C.pw_pos 14)
  have e : C.r = (C.pw 14)⁻¹ * (C.pw 14)⁻¹ := by rw [LayerData.r_pw, ← mul_inv, ← C.pw_add]
  refine Real.le_sqrt_of_sq_le (le_trans ?_ h)
  rw [e]
  calc (C.L⁻¹ * (C.pw 14)⁻¹) ^ 2 = C.L⁻¹ * (C.L⁻¹ * ((C.pw 14)⁻¹ * (C.pw 14)⁻¹)) := by ring
    _ ≤ 1 * (C.L⁻¹ * ((C.pw 14)⁻¹ * (C.pw 14)⁻¹)) := by gcongr
    _ = _ := one_mul _

namespace LayerData

variable (D : LayerData k)

/-- **Property (c)**: (B3) and (B4) for the new pump. -/
theorem rotates : ∀ᶠ C in ev k,
    Rotates (D.phiS C) (C.tf - 2 / C.gr) (C.tf - 1 / C.gr) C.lam (1 / (qq k : ℝ)) C.L C.Γ := by
  obtain ⟨N, hN⟩ := D.ev_strainD'
  filter_upwards [D.ev_strainD, D.ev_strainE₁, D.ev_strainE₂, hN, ev_L_pow (k := k) 10000 1,
    ev_L_pow (k := k) 100 (N + 2), ev_L_pow (k := k) 1 3, ev_const_le_L (k := k) kmax] with C h1 h2 h3 h4 g1 g2 g3 g4
  have hL := C.L_pos
  have hL1 := C.one_le_L
  have hLi := inv_pos.2 hL
  have hΛ := C.Λ_pos
  have hr := C.r_pos
  have hΓ := C.Γ_pos
  have hgr := C.gr_pos
  have eΓ : C.Γ = C.pw 200 := by rw [C.pw_eq, C.Γ_eq]
  rw [pow_one] at g1
  have cL : C.L * C.L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  -- the lower bound for the frequency
  have f1 : ∀ t ∈ Wn C, C.pw 186 * C.L⁻¹ ≤ C.Γ * √(strainD (D.phiS C) C.Γ t) := fun t ht => by
    have h5 := sqrt_ge (h1 t ht).1
    have e : C.pw 200 = C.pw 186 * C.pw 14 := (C.pw_add 186 14).symm ▸ rfl
    have c14 : C.pw 14 * (C.pw 14)⁻¹ = 1 := mul_inv_cancel₀ (C.pw_pos 14).ne'
    calc C.pw 186 * C.L⁻¹ = C.Γ * (C.L⁻¹ * (C.pw 14)⁻¹) := by
          rw [eΓ, e]; linear_combination (-(C.pw 186 * C.L⁻¹)) * c14
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hΓ.le
  have hqq : (0 : ℝ) < qq k := by have := qq_ge k; exact_mod_cast (by omega : 0 < qq k)
  refine ⟨hΓ, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, h3, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [eΓ]; exact pw_le_lam C (by norm_num)
  · -- `λ⁻¹ ≤ d`
    refine le_trans ?_ (h1 t ht).1
    rw [r_pw, ← mul_inv]
    refine inv_anti₀ (mul_pos hL (C.pw_pos 28)) ?_
    calc C.L * C.pw 28 ≤ C.pw 1 * C.pw 28 := by
          refine mul_le_mul_of_nonneg_right ?_ (C.pw_pos 28).le
          rw [C.pw_eq 1, pow_one]; exact L_le_Λ C
      _ = C.pw 29 := (C.pw_add 1 28).symm
      _ ≤ _ := pw_le_lam C (by norm_num)
  · -- `d ≤ Λ⁻¹`
    refine (h1 t ht).2.trans ?_
    have e1 : C.lam ^ (-(1 / (qq k : ℝ))) = C.Λ⁻¹ := by
      rw [lam_rpow]
      have : (qq k : ℝ) * -(1 / (qq k : ℝ)) = -1 := by field_simp
      rw [this, Real.rpow_neg_one]
    rw [e1, r_pw]
    have h5 : (C.pw 28)⁻¹ ≤ (C.pw 2)⁻¹ := inv_anti₀ (C.pw_pos 2) (C.pw_le (by norm_num))
    calc C.L * (C.pw 28)⁻¹ ≤ C.Λ * (C.pw 2)⁻¹ := mul_le_mul (L_le_Λ C) h5 (inv_pos.2 (C.pw_pos 28)).le hΛ.le
      _ = C.Λ⁻¹ := by rw [C.pw_eq]; field_simp
  · -- `ε₁`
    refine (h2 t ht).trans ?_
    have h5 := sqrt_ge (h1 t ht).1
    have e : C.pw 27 = C.pw 13 * C.pw 14 := (C.pw_add 13 14).symm ▸ rfl
    have p14 := inv_pos.2 (C.pw_pos 14)
    have h6 : (C.pw 13)⁻¹ ≤ C.L⁻¹ / 100 := by
      rw [inv_eq_one_div, inv_eq_one_div, div_div, div_le_div_iff₀ (C.pw_pos 13) (by positivity)]
      have := Λ_le_pw C (n := 13) (by norm_num)
      linarith
    calc (C.pw 27)⁻¹ = (C.pw 13)⁻¹ * (C.pw 14)⁻¹ := by rw [e, mul_inv]
      _ ≤ C.L⁻¹ / 100 * (C.pw 14)⁻¹ := mul_le_mul_of_nonneg_right h6 p14.le
      _ = C.L⁻¹ * (C.pw 14)⁻¹ / 100 := by ring
      _ ≤ _ := by linarith
  · -- the derivative of `d`
    refine (h4 t ht).trans ?_
    obtain ⟨d1, -⟩ := h1 t ht
    set d := strainD (D.phiS C) C.Γ t
    have h5 := sqrt_ge d1
    have hd : 0 < d := lt_of_lt_of_le (mul_pos hLi hr) d1
    have e1 : d ^ (3 / 2 : ℝ) = d * √d := by
      rw [Real.sqrt_eq_rpow]
      nth_rewrite 2 [← Real.rpow_one d]
      rw [← Real.rpow_add hd]; norm_num
    have p14 := inv_pos.2 (C.pw_pos 14)
    have h6 : C.L⁻¹ * C.r * (C.L⁻¹ * (C.pw 14)⁻¹) ≤ d * √d := mul_le_mul d1 h5 (mul_pos hLi p14).le hd.le
    have e2 : C.pw 200 = C.pw 158 * (C.pw 28 * C.pw 14) := by rw [← C.pw_add, ← C.pw_add]
    have e3 : C.pw 158 = C.Λ * C.pw 157 := by rw [C.pw_add 157 1, C.pw_eq 1, pow_one, mul_comm]
    have c14 : C.pw 14 * (C.pw 14)⁻¹ = 1 := mul_inv_cancel₀ (C.pw_pos 14).ne'
    have c28 : C.pw 28 * (C.pw 28)⁻¹ = 1 := mul_inv_cancel₀ (C.pw_pos 28).ne'
    have e4 : C.Γ * (C.L⁻¹ * C.r * (C.L⁻¹ * (C.pw 14)⁻¹)) = C.Λ * C.pw 157 * (C.L⁻¹ * C.L⁻¹) := by
      rw [eΓ, e2, r_pw, ← e3]
      calc C.pw 158 * (C.pw 28 * C.pw 14) * (C.L⁻¹ * (C.pw 28)⁻¹ * (C.L⁻¹ * (C.pw 14)⁻¹)) =
          C.pw 158 * (C.L⁻¹ * C.L⁻¹) * (C.pw 28 * (C.pw 28)⁻¹) * (C.pw 14 * (C.pw 14)⁻¹) := by ring
        _ = _ := by rw [c14, c28, mul_one, mul_one]
    have p157 := C.pw_pos 157
    have h7 : C.L ^ N * 100 ≤ C.Λ * (C.L⁻¹ * C.L⁻¹) := by
      calc C.L ^ N * 100 = 100 * C.L ^ (N + 2) * (C.L⁻¹ * C.L⁻¹) := by
            rw [pow_add]; linear_combination (-(100 * C.L ^ N * (C.L * C.L⁻¹ + 1))) * cL
        _ ≤ _ := mul_le_mul_of_nonneg_right g2 (mul_pos hLi hLi).le
    have h8 : C.L ^ N * C.pw 157 * 100 ≤ C.Γ * (d * √d) := by
      calc C.L ^ N * C.pw 157 * 100 = (C.L ^ N * 100) * C.pw 157 := by ring
        _ ≤ (C.Λ * (C.L⁻¹ * C.L⁻¹)) * C.pw 157 := mul_le_mul_of_nonneg_right h7 p157.le
        _ = C.Γ * (C.L⁻¹ * C.r * (C.L⁻¹ * (C.pw 14)⁻¹)) := by rw [e4]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 hΓ.le
    rw [e1]; linarith
  · -- many turns per unit of time
    refine le_trans ?_ (f1 t ht)
    have h5 := Λ_le_pw C (n := 186) (by norm_num)
    calc (1 : ℝ) = C.L * C.L⁻¹ := cL.symm
      _ ≤ C.pw 186 * C.L⁻¹ := mul_le_mul_of_nonneg_right ((L_le_Λ C).trans h5) hLi.le
  · -- the number of turns
    have hi : 0 < 1 / C.gr := by positivity
    have hlt : C.tf - 2 / C.gr ≤ C.tf - 1 / C.gr := by
      have : 2 / C.gr = 2 * (1 / C.gr) := by ring
      linarith
    have hcont : Continuous fun t => C.Γ * √(strainD (D.phiS C) C.Γ t) :=
      continuous_const.mul (continuous_strainD _ _).sqrt
    have h5 := intervalIntegral.integral_mono_on (μ := volume) hlt (f := fun _ => C.pw 186 * C.L⁻¹)
      (g := fun t => C.Γ * √(strainD (D.phiS C) C.Γ t)) intervalIntegrable_const (hcont.intervalIntegrable _ _) f1
    refine le_trans ?_ h5
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have e1 : C.tf - 1 / C.gr - (C.tf - 2 / C.gr) = 1 / C.gr := by ring
    have e2 : C.pw 186 = C.Λ * (C.Λ * C.pw 184) := by
      rw [C.pw_add 184 2, C.pw_eq 2]; ring
    have p184 := C.pw_pos 184
    have h6 : C.gr ≤ C.L * C.pw 184 := by
      rw [C.gr_eq]; exact mul_le_mul_of_nonneg_right ((k0_mem C).2.trans g4) p184.le
    rw [e1, e2, one_div, inv_mul_eq_div, le_div_iff₀ hgr]
    have h7 : C.L * (C.L * C.L) ≤ C.Λ * C.Λ := by
      have : C.L * (C.L * C.L) = 1 * C.L ^ 3 := by ring
      rw [this]
      exact g3.trans (le_mul_of_one_le_left hΛ.le C.one_le_Λ)
    calc C.L * C.gr ≤ C.L * (C.L * C.pw 184) := mul_le_mul_of_nonneg_left h6 hL.le
      _ = C.L * (C.L * C.L) * C.pw 184 * C.L⁻¹ := by
          linear_combination (-(C.L * C.L * C.pw 184)) * cL
      _ ≤ C.Λ * C.Λ * C.pw 184 * C.L⁻¹ := by gcongr
      _ = _ := by ring

end LayerData

end MHD
