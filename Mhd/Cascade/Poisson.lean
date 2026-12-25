/-
The inverse of the Laplacian on `𝕋²`, for functions that depend smoothly on time: for every smooth
`F(t, x)`, periodic in `x`, there is a smooth `ϕ(t, x)`, periodic in `x`, with
`Δϕ(t, ·) = F(t, ·) - mean of F(t, ·)` for `t ∈ [0, 2]`.
-/
import Mhd.Cascade.PoissonUnit

open Set Real
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- A cut-off in time equal to `1` on `[0, 2]`. -/
def timeBump : ContDiffBump (1 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩

/-- `ξ(t) = (t - 1)/2` on `[0, 2]`, with values in `[-3/4, 3/4]`. -/
def xiT (t : ℝ) : ℝ := (t - 1) / 2 * timeBump t

theorem xiT_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 2) : xiT t = (t - 1) / 2 := by
  have : t ∈ Metric.closedBall (1 : ℝ) timeBump.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -1 ≤ t - 1 ∧ t - 1 ≤ 1
    constructor <;> linarith [h.1, h.2]
  rw [xiT, timeBump.one_of_mem_closedBall this, mul_one]

theorem abs_xiT_le (t : ℝ) : |xiT t| ≤ 3 / 4 := by
  by_cases h : t ∈ Metric.ball (1 : ℝ) timeBump.rOut
  · rw [Metric.mem_ball, Real.dist_eq] at h
    change |t - 1| < 3 / 2 at h
    rw [xiT, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg timeBump.nonneg]
    have h1 : timeBump t ≤ 1 := timeBump.le_one
    have h0 : 0 ≤ timeBump t := timeBump.nonneg
    have h2 := abs_nonneg (t - 1)
    nlinarith
  · have h0 : timeBump t = 0 := timeBump.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using h)
    rw [xiT, h0, mul_zero, abs_zero]; norm_num

theorem contDiff_xiT : ContDiff ℝ ∞ xiT :=
  ((contDiff_id.sub contDiff_const).div_const 2).mul timeBump.contDiff

/-- The new time variable `θ(t) = arcsin(ξ(t)) / (2π)`. -/
def thetaT : SF ℝ ℝ :=
  ⟨fun t => Real.arcsin (xiT t) / (2 * π), by
    refine ContDiff.div_const ?_ _
    rw [contDiff_iff_contDiffAt]
    intro t
    have h := abs_le.1 (abs_xiT_le t)
    exact (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp t contDiff_xiT.contDiffAt⟩

theorem sin_thetaT {t : ℝ} (h : t ∈ Icc (0 : ℝ) 2) : 1 + 2 * Real.sin (2 * π * thetaT t) = t := by
  have hp := Real.pi_pos
  have h1 : 2 * π * thetaT t = Real.arcsin (xiT t) := by
    change 2 * π * (Real.arcsin (xiT t) / (2 * π)) = _
    field_simp
  have h2 := abs_le.1 (abs_xiT_le t)
  rw [h1, Real.sin_arcsin (by linarith) (by linarith), xiT_eq h]
  ring

theorem IsPer.int1 {𝕜 : Type*} [RCLike 𝕜] {a : SF3 𝕜} (ha : IsPer a) (t x y : ℝ) (m : ℤ) :
    a ![t, x + 2 * π * m, y] = a ![t, x, y] := by
  have h : Function.Periodic (fun s : ℝ => a ![t, s, y]) (2 * π) := fun s => ha.p1 t s y
  have := (h.int_mul m) x
  simpa [mul_comm] using this

theorem IsPer.int2 {𝕜 : Type*} [RCLike 𝕜] {a : SF3 𝕜} (ha : IsPer a) (t x y : ℝ) (m : ℤ) :
    a ![t, x, y + 2 * π * m] = a ![t, x, y] := by
  have h : Function.Periodic (fun s : ℝ => a ![t, x, s]) (2 * π) := fun s => ha.p2 t x s
  have := (h.int_mul m) y
  simpa [mul_comm] using this

/-- The change of variables that makes `F` periodic in the three variables. -/
def unitVars : Fin 3 → SF3 ℝ :=
  ![SF.const 1 + SF.const 2 * comp1 (SF.const (2 * π) * X 0) ⟨Real.sin, Real.contDiff_sin⟩,
    SF.const (2 * π) * X 1, SF.const (2 * π) * X 2]

/-- The inverse change of variables, for the times in `[0, 2]`. -/
def backVars : Fin 3 → SF3 ℝ :=
  ![lift 0 thetaT, SF.const ((2 * π)⁻¹) * X 1, SF.const ((2 * π)⁻¹) * X 2]

theorem unitVars_apply (y : Pt 3) : (fun i => unitVars i y) =
    ![1 + 2 * Real.sin (2 * π * y 0), 2 * π * y 1, 2 * π * y 2] := by
  ext i; fin_cases i <;> simp [unitVars]

theorem backVars_apply (p : Pt 3) : (fun i => backVars i p) =
    ![thetaT (p 0), (2 * π)⁻¹ * p 1, (2 * π)⁻¹ * p 2] := by
  ext i; fin_cases i <;> simp [backVars]

theorem pd1_backVars (H : SF3 ℂ) : SF.pd 1 (subst backVars H) =
    SF.const (((2 * π)⁻¹ : ℝ) : ℂ) * subst backVars (SF.pd 1 H) := by
  rw [pd_subst, Fin.sum_univ_three]
  simp [backVars, pd_X, pd_lift_ne]
  ring

theorem pd2_backVars (H : SF3 ℂ) : SF.pd 2 (subst backVars H) =
    SF.const (((2 * π)⁻¹ : ℝ) : ℂ) * subst backVars (SF.pd 2 H) := by
  rw [pd_subst, Fin.sum_univ_three]
  simp [backVars, pd_X, pd_lift_ne]
  ring

theorem exists_poisson_aux (F : SF3 ℝ) (hF : IsPer F) :
    ∃ (ϕ : SF3 ℝ) (K : ℝ → ℝ), IsPer ϕ ∧
      ∀ t ∈ Icc (0 : ℝ) 2, ∀ x y : ℝ, lap ϕ ![t, x, y] = F ![t, x, y] - K t := by
  set G : SF3 ℂ := subst unitVars (ofReal F) with hG
  have hGv : ∀ y : Pt 3, G y =
      ((F ![1 + 2 * Real.sin (2 * π * y 0), 2 * π * y 1, 2 * π * y 2] : ℝ) : ℂ) := by
    intro y; rw [hG, subst_apply, unitVars_apply, ofReal_apply]; rfl
  have hGp : ∀ m : Fin 3 → ℤ, Function.Periodic (⇑G) fun i => (m i : ℝ) := by
    intro m y
    rw [hGv, hGv]
    have e0 : Real.sin (2 * π * (y + fun i => (m i : ℝ)) 0) = Real.sin (2 * π * y 0) := by
      rw [Pi.add_apply, mul_add, mul_comm (2 * π) (m 0 : ℝ), Real.sin_add_int_mul_two_pi]
    have e1 : 2 * π * (y + fun i => (m i : ℝ)) 1 = 2 * π * y 1 + 2 * π * (m 1 : ℤ) := by
      rw [Pi.add_apply, mul_add]
    have e2 : 2 * π * (y + fun i => (m i : ℝ)) 2 = 2 * π * y 2 + 2 * π * (m 2 : ℤ) := by
      rw [Pi.add_apply, mul_add]
    rw [e0, e1, e2, hF.int1, hF.int2]
  obtain ⟨H, K, hHp, hHK, hK⟩ := exists_poisson_unit G hGp
  have hp := Real.pi_pos
  refine ⟨re (SF.const (((2 * π) ^ 2 : ℝ) : ℂ) * subst backVars H),
    fun t => (K ![thetaT t, 0, 0]).re, ?_, ?_⟩
  · intro p
    have key : ∀ (q : Pt 3) (m : Fin 3 → ℤ),
        (fun i => backVars i q) = (fun i => backVars i p) + (fun i => (m i : ℝ)) →
        re (SF.const (((2 * π) ^ 2 : ℝ) : ℂ) * subst backVars H) q =
          re (SF.const (((2 * π) ^ 2 : ℝ) : ℂ) * subst backVars H) p := by
      intro q m hq
      simp only [re_apply, coe_mul, Pi.mul_apply, subst_apply, const_apply]
      rw [hq, hHp m]
    constructor
    · refine key _ ![0, 1, 0] ?_
      rw [backVars_apply, backVars_apply]
      ext i; fin_cases i
      · simp
      · simp [mul_add]; field_simp
      · simp
    · refine key _ ![0, 0, 1] ?_
      rw [backVars_apply, backVars_apply]
      ext i; fin_cases i
      · simp
      · simp
      · simp [mul_add]; field_simp
  · intro t ht x y
    have h1 : lap (re (SF.const (((2 * π) ^ 2 : ℝ) : ℂ) * subst backVars H)) =
        re (subst backVars (lap H)) := by
      rw [lap, pd_re, pd_re, pd_re, pd_re, ← re_add, lap, map_add]
      congr 1
      simp only [pd_mul, pd_const, mul_zero, add_zero, pd1_backVars, pd2_backVars]
      have hc : (SF.const (((2 * π) ^ 2 : ℝ) : ℂ) : SF3 ℂ) * SF.const (((2 * π)⁻¹ : ℝ) : ℂ) *
          SF.const (((2 * π)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← map_mul, ← map_mul, ← map_one (SF.const : ℂ →+* SF3 ℂ)]
        congr 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        field_simp
      linear_combination (subst backVars (SF.pd 1 (SF.pd 1 H)) +
        subst backVars (SF.pd 2 (SF.pd 2 H))) * hc
    have hb : ∀ S : SF3 ℂ, subst backVars S ![t, x, y] =
        S ![thetaT t, (2 * π)⁻¹ * x, (2 * π)⁻¹ * y] := by
      intro S; rw [subst_apply, backVars_apply]; rfl
    rw [h1, hHK, map_sub, re_sub, coe_sub, Pi.sub_apply, re_apply, re_apply, hb, hb]
    congr 1
    · rw [hGv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [sin_thetaT ht]
      have e1 : 2 * π * ((2 * π)⁻¹ * x) = x := by field_simp
      have e2 : 2 * π * ((2 * π)⁻¹ * y) = y := by field_simp
      rw [e1, e2]
      exact Complex.ofReal_re _
    · change RCLike.re (K _) = RCLike.re (K _)
      congr 1
      exact hK _ _ (by simp)

/-- **The inverse of the Laplacian on the torus.** -/
theorem exists_poisson (F : SF3 ℝ) (hF : IsPer F) :
    ∃ ϕ : SF3 ℝ, IsPer ϕ ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x y : ℝ,
      lap ϕ ![t, x, y] = F ![t, x, y] - ((2 * π) ^ 2)⁻¹ * cellInt F t := by
  obtain ⟨ϕ, K, hϕ, h⟩ := exists_poisson_aux F hF
  refine ⟨ϕ, hϕ, fun t ht x y => ?_⟩
  rw [h t ht]
  congr 1
  have h1 : cellInt (lap ϕ) t = 0 := by
    rw [lap, cellInt_add, cellInt_pd1 (hϕ.pd 1), cellInt_pd2 (hϕ.pd 2), add_zero]
  have hp := Real.pi_pos
  have hc : Continuous (Function.uncurry fun x y : ℝ => F ![t, x, y]) :=
    F.continuous.comp (continuous_vec3.comp (Continuous.prodMk_right t))
  have h2 : cellInt (lap ϕ) t = cellInt F t - (2 * π) ^ 2 * K t := by
    simp only [cellInt, h t ht]
    have e1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * π), (F ![t, x, y] - K t) =
        (∫ y in (0 : ℝ)..(2 * π), F ![t, x, y]) - 2 * π * K t := by
      intro x
      rw [intervalIntegral.integral_sub]
      · simp
      · exact (hc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
    simp only [e1]
    rw [intervalIntegral.integral_sub]
    · simp; ring
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _).intervalIntegrable
        _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [h1] at h2
  field_simp
  linarith

end MHD
