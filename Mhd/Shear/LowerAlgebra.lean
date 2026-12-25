/-
The pointwise algebraic inequalities behind the lower bounds of the Wronskian in `Mhd/Shear/Lower.lean`.
-/
import Mathlib

noncomputable section

namespace MHD

/-- The coefficients: the real and imaginary parts of `v/(u - iν)` for `ν = μ` and `ν = jμ`. -/
theorem algCoef {u v μ j : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) (hv : 0 ≤ v) (hμ : 0 < μ) (hj : 2 ≤ j)
    (hjμ : j * μ ≤ 1) : ∃ X e : ℝ,
    v * u / (u ^ 2 + (j * μ) ^ 2) - v * u / (u ^ 2 + μ ^ 2) = -X ∧ 6 / 100 * (v * μ ^ 2) ≤ X ∧
    v * (j * μ) / (u ^ 2 + (j * μ) ^ 2) = j * (v * μ / (u ^ 2 + μ ^ 2)) - e ∧ 0 ≤ e ∧
    e ≤ v * j ^ 3 * μ ^ 3 / 16 ∧
    0 ≤ v * μ / (u ^ 2 + μ ^ 2) ∧ v * μ / (u ^ 2 + μ ^ 2) ≤ v * μ / 4 ∧
    0 ≤ v * (j * μ) / (u ^ 2 + (j * μ) ^ 2) ∧ v * (j * μ) / (u ^ 2 + (j * μ) ^ 2) ≤ v * (j * μ) / 4 := by
  have hj0 : 0 < j := by linarith
  have hμ1 : μ ≤ 1 := by nlinarith
  have hjm0 : 0 < j * μ := by positivity
  have hu4 : 4 ≤ u ^ 2 := by nlinarith
  have hu9 : u ^ 2 ≤ 9 := by nlinarith
  have d1l : 4 ≤ u ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg μ]
  have d2l : 4 ≤ u ^ 2 + (j * μ) ^ 2 := by nlinarith [sq_nonneg (j * μ)]
  have d1u : u ^ 2 + μ ^ 2 ≤ 10 := by nlinarith
  have d2u : u ^ 2 + (j * μ) ^ 2 ≤ 10 := by nlinarith
  generalize hD₁ : u ^ 2 + μ ^ 2 = D₁ at *
  generalize hD₂ : u ^ 2 + (j * μ) ^ 2 = D₂ at *
  have d1p : 0 < D₁ := by linarith
  have d2p : 0 < D₂ := by linarith
  have hdiff : D₂ - D₁ = (j ^ 2 - 1) * μ ^ 2 := by rw [← hD₁, ← hD₂]; ring
  have hj3 : 3 ≤ j ^ 2 - 1 := by nlinarith
  have hq0 : 0 < (D₁ * D₂)⁻¹ := by positivity
  have hq1 : 1 / 100 ≤ (D₁ * D₂)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
  have hq2 : (D₁ * D₂)⁻¹ ≤ 1 / 16 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  refine ⟨v * u * (D₂ - D₁) * (D₁ * D₂)⁻¹, v * (j * μ) * (D₂ - D₁) * (D₁ * D₂)⁻¹, ?_, ?_, ?_, ?_, ?_, by positivity,
    by gcongr, by positivity, by gcongr⟩
  · field_simp; ring
  · rw [hdiff]
    calc 6 / 100 * (v * μ ^ 2) = v * 2 * (3 * μ ^ 2) * (1 / 100) := by ring
      _ ≤ v * u * ((j ^ 2 - 1) * μ ^ 2) * (D₁ * D₂)⁻¹ := by gcongr
  · field_simp; ring
  · rw [hdiff]
    have : 0 ≤ j ^ 2 - 1 := by linarith
    positivity
  · rw [hdiff]
    have h0 : 0 ≤ j ^ 2 - 1 := by linarith
    calc v * (j * μ) * ((j ^ 2 - 1) * μ ^ 2) * (D₁ * D₂)⁻¹
        ≤ v * (j * μ) * (j ^ 2 * μ ^ 2) * (1 / 16) := by gcongr; linarith
      _ = _ := by ring

/-- The estimate with abstract coefficients. -/
theorem algMain {v μ j a₁ b₁ a₂ b₂ A c X e β β₂ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hj : 2 ≤ j) (hc : 0 < c) (hA : 0 ≤ A) (ha₁ : |a₁| ≤ A) (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ A * μ)
    (hb₂ : |b₂| ≤ A * (j * μ)) (hd : |a₂ - a₁| ≤ A * (j * μ)) (hc₁ : c ≤ a₁) (hc₂ : c ≤ a₂)
    (hsm : A ^ 2 * j * μ ^ 2 ≤ c ^ 2 / 2) (hX : 6 / 100 * (v * μ ^ 2) ≤ X) (hβe : β₂ = j * β - e)
    (he0 : 0 ≤ e) (heu : e ≤ v * j ^ 3 * μ ^ 3 / 16) (hβ0 : 0 ≤ β) (hβu : β ≤ v * μ / 4) (hβ20 : 0 ≤ β₂)
    (hβ2u : β₂ ≤ v * (j * μ) / 4) :
    -X * (a₂ * a₁ - b₂ * b₁) - (β₂ - β) * (a₂ * b₁ + b₂ * a₁) ≤
    v * (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) - (j - 1) * (β * (a₁ * b₁)) -
      (j - 1) / j * (β₂ * (a₂ * b₂)) := by
  have hj0 : 0 < j := by linarith
  have hp : 0 ≤ v * A ^ 2 * j ^ 3 * μ ^ 3 := by positivity
  -- the main term
  have hm1 : c ^ 2 / 2 ≤ a₂ * a₁ - b₂ * b₁ := by
    have h1 : c ^ 2 ≤ a₂ * a₁ := by nlinarith
    have h2 : |b₂ * b₁| ≤ A ^ 2 * j * μ ^ 2 := by
      rw [abs_mul]
      calc |b₂| * |b₁| ≤ (A * (j * μ)) * (A * μ) := by gcongr
        _ = _ := by ring
    linarith [(abs_le.1 h2).2]
  have hm2 : -X * (a₂ * a₁ - b₂ * b₁) ≤ -(3 / 100) * c ^ 2 * μ ^ 2 * v := by
    have h2 : 0 ≤ 6 / 100 * (v * μ ^ 2) := by positivity
    have h3 := mul_le_mul hX hm1 (by positivity) (h2.trans hX)
    linarith
  -- the other terms
  have t1 : |e * a₂ * b₁| ≤ v * A ^ 2 * j ^ 3 * μ ^ 3 / 16 := by
    rw [abs_mul, abs_mul, abs_of_nonneg he0]
    calc e * |a₂| * |b₁| ≤ (v * j ^ 3 * μ ^ 3 / 16) * A * (A * μ) := by gcongr
      _ = v * A ^ 2 * j ^ 3 * μ ^ 3 / 16 * μ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hμ1
  have t2 : |(j - 1) * β * (a₂ - a₁) * b₁| ≤ v * A ^ 2 * j ^ 3 * μ ^ 3 / 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ j - 1)]
    calc (j - 1) * β * |a₂ - a₁| * |b₁| ≤ j * (v * μ / 4) * (A * (j * μ)) * (A * μ) := by
          gcongr; linarith
      _ = v * A ^ 2 * μ ^ 3 / 4 * j ^ 2 := by ring
      _ ≤ v * A ^ 2 * μ ^ 3 / 4 * j ^ 3 := by
          gcongr
          · linarith
          · norm_num
      _ = _ := by ring
  have t3 : |e / j * b₂ * a₁| ≤ v * A ^ 2 * j ^ 3 * μ ^ 3 / 16 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e / j)]
    calc e / j * |b₂| * |a₁| ≤ (v * j ^ 3 * μ ^ 3 / 16) / j * (A * (j * μ)) * A := by gcongr
      _ = v * A ^ 2 * j ^ 3 * μ ^ 3 / 16 * μ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hμ1
  have t4 : |(j - 1) / j * β₂ * (a₁ - a₂) * b₂| ≤ v * A ^ 2 * j ^ 3 * μ ^ 3 / 4 := by
    have h1 : (j - 1) / j ≤ 1 := by rw [div_le_one hj0]; linarith
    have h2 : 0 ≤ (j - 1) / j := div_nonneg (by linarith) hj0.le
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ20, abs_of_nonneg h2, abs_sub_comm]
    calc (j - 1) / j * β₂ * |a₂ - a₁| * |b₂| ≤ 1 * (v * (j * μ) / 4) * (A * (j * μ)) * (A * (j * μ)) := by
          gcongr
      _ = _ := by ring
  have h3 : (j - 1) / j * β₂ = β₂ - β + e / j := by rw [hβe]; field_simp; ring
  have h4 : β₂ - β = (j - 1) * β - e := by rw [hβe]; ring
  have key : -X * (a₂ * a₁ - b₂ * b₁) - (β₂ - β) * (a₂ * b₁ + b₂ * a₁) =
      -X * (a₂ * a₁ - b₂ * b₁) + e * a₂ * b₁ - (j - 1) * β * (a₂ - a₁) * b₁ +
        e / j * b₂ * a₁ - (j - 1) / j * β₂ * (a₁ - a₂) * b₂ - (j - 1) * (β * (a₁ * b₁)) -
        (j - 1) / j * (β₂ * (a₂ * b₂)) := by
    linear_combination (a₂ * b₁) * (-h4) + (b₂ * a₁) * h3
  rw [key]
  have s1 := (abs_le.1 t1).2
  have s2 := (abs_le.1 t2).1
  have s3 := (abs_le.1 t3).2
  have s4 := (abs_le.1 t4).1
  linarith

/-- The pointwise inequality behind the lower bound at the resonant wavenumbers. -/
theorem algE {u v μ j a₁ b₁ a₂ b₂ A c : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) (hv : 0 ≤ v) (hμ : 0 < μ)
    (hj : 2 ≤ j) (hjμ : j * μ ≤ 1) (hc : 0 < c) (hA : 0 ≤ A) (ha₁ : |a₁| ≤ A) (ha₂ : |a₂| ≤ A)
    (hb₁ : |b₁| ≤ A * μ) (hb₂ : |b₂| ≤ A * (j * μ)) (hd : |a₂ - a₁| ≤ A * (j * μ)) (hc₁ : c ≤ a₁)
    (hc₂ : c ≤ a₂) (hsm : A ^ 2 * j * μ ^ 2 ≤ c ^ 2 / 2) :
    (v * u / (u ^ 2 + (j * μ) ^ 2) - v * u / (u ^ 2 + μ ^ 2)) * (a₂ * a₁ - b₂ * b₁) -
      (v * (j * μ) / (u ^ 2 + (j * μ) ^ 2) - v * μ / (u ^ 2 + μ ^ 2)) * (a₂ * b₁ + b₂ * a₁) ≤
    v * (-(3 / 100) * c ^ 2 * μ ^ 2 + A ^ 2 * j ^ 3 * μ ^ 3) -
      (j - 1) * (v * μ / (u ^ 2 + μ ^ 2) * (a₁ * b₁)) -
      (j - 1) / j * (v * (j * μ) / (u ^ 2 + (j * μ) ^ 2) * (a₂ * b₂)) := by
  obtain ⟨X, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := algCoef hu2 hu3 hv hμ hj hjμ
  rw [h1]
  exact algMain hv hμ (by nlinarith) hj hc hA ha₁ ha₂ hb₁ hb₂ hd hc₁ hc₂ hsm h2 h3 h4 h5 h6 h7 h8 h9

/-- The pointwise inequality behind the lower bound of the coefficient `ς`. -/
theorem algC {u v μ a b A c : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) (hv : 0 ≤ v) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ A * μ) (hc : 0 < c) (hca : c ≤ a)
    (hsm : A ^ 2 * μ ≤ c ^ 2 / 4) :
    2 / μ * (v * μ / (u ^ 2 + μ ^ 2) * (a * b)) + v * (c ^ 2 / 100 * μ) ≤
      v * (2 * (u ^ 2 - μ ^ 2) * (a * b) + 2 * u * μ * (a ^ 2 - b ^ 2)) / (u ^ 2 + μ ^ 2) ^ 2 := by
  have hu4 : 4 ≤ u ^ 2 := by nlinarith
  have hDl : 4 ≤ u ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg μ]
  have hDu : u ^ 2 + μ ^ 2 ≤ 10 := by nlinarith
  have hDp : 0 < u ^ 2 + μ ^ 2 := by linarith
  have e : v * (2 * (u ^ 2 - μ ^ 2) * (a * b) + 2 * u * μ * (a ^ 2 - b ^ 2)) / (u ^ 2 + μ ^ 2) ^ 2 -
      2 / μ * (v * μ / (u ^ 2 + μ ^ 2) * (a * b)) =
      v * ((-(4 * μ ^ 2) * (a * b) + 2 * u * μ * (a ^ 2 - b ^ 2)) / (u ^ 2 + μ ^ 2) ^ 2) := by
    field_simp; ring
  have hab : |a * b| ≤ A ^ 2 * μ := by
    rw [abs_mul]
    calc |a| * |b| ≤ A * (A * μ) := by gcongr
      _ = _ := by ring
  have hb2 : b ^ 2 ≤ A ^ 2 * μ := by
    have h1 : b ^ 2 ≤ (A * μ) ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : (A * μ) ^ 2 ≤ A ^ 2 * μ := by
      have : μ ^ 2 ≤ μ := by nlinarith
      calc (A * μ) ^ 2 = A ^ 2 * μ ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have ha2 : c ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hc.le hca 2
  have hN : c ^ 2 * μ ≤ -(4 * μ ^ 2) * (a * b) + 2 * u * μ * (a ^ 2 - b ^ 2) := by
    have h1 : 3 / 4 * c ^ 2 ≤ a ^ 2 - b ^ 2 := by linarith
    have h2 : 4 * μ * (3 / 4 * c ^ 2) ≤ 2 * u * μ * (a ^ 2 - b ^ 2) := by
      have : 4 * μ ≤ 2 * u * μ := by nlinarith
      have h3 : 0 ≤ 3 / 4 * c ^ 2 := by positivity
      exact mul_le_mul this h1 h3 (by positivity)
    have h3 : 4 * μ ^ 2 * (a * b) ≤ 4 * μ ^ 2 * (c ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (((abs_le.1 hab).2).trans hsm) (by positivity)
    have h4 : 4 * μ ^ 2 * (c ^ 2 / 4) ≤ c ^ 2 * μ := by
      have : μ ^ 2 ≤ μ := by nlinarith
      nlinarith [sq_nonneg c]
    have h5 : 0 ≤ c ^ 2 * μ := by positivity
    linarith
  have hfr : c ^ 2 / 100 * μ ≤ (-(4 * μ ^ 2) * (a * b) + 2 * u * μ * (a ^ 2 - b ^ 2)) / (u ^ 2 + μ ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (u ^ 2 + μ ^ 2) ^ 2 ≤ 100 := by nlinarith
    calc c ^ 2 / 100 * μ * (u ^ 2 + μ ^ 2) ^ 2 ≤ c ^ 2 / 100 * μ * 100 := by gcongr
      _ = c ^ 2 * μ := by ring
      _ ≤ _ := hN
  have := mul_le_mul_of_nonneg_left hfr hv
  linarith

end MHD
