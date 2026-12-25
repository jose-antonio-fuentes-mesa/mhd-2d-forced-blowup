/-
Functions of `(t, x)` which are `2π`-periodic in `x`: integrals over the period cell, and the
periodisation of a function which vanishes for `|x|_∞ > 1` (Section 1.6 of the paper).
-/
import Mhd.Skeleton.Pump

open Set MeasureTheory Real
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Periodic functions -/

/-- `a(t, x)` is `2π`-periodic in `x₁` and `x₂`. -/
def IsPer (a : SF3 𝕜) : Prop :=
  ∀ p : Pt 3, a (p + (2 * π) • Pi.single 1 (1 : ℝ)) = a p ∧
    a (p + (2 * π) • Pi.single 2 (1 : ℝ)) = a p

theorem IsPer.add {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) : IsPer (a + b) := fun p => by
  simp [ha p, hb p]

theorem IsPer.sub {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) : IsPer (a - b) := fun p => by
  simp [ha p, hb p]

theorem IsPer.neg {a : SF3 𝕜} (ha : IsPer a) : IsPer (-a) := fun p => by simp [ha p]

theorem IsPer.mul {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) : IsPer (a * b) := fun p => by
  simp [ha p, hb p]

theorem IsPer.const (c : 𝕜) : IsPer (SF.const c : SF3 𝕜) := fun p => by simp

theorem IsPer.zero : IsPer (0 : SF3 𝕜) := fun p => by simp

theorem SF.D_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : SF E 𝕜) {v : E}
    (h : ∀ p, a (p + v) = a p) (w p : E) : D w a (p + v) = D w a p := by
  rw [D_apply, D_apply, ← fderiv_comp_add_right]
  congr 2
  funext q
  exact h q

theorem IsPer.pd {a : SF3 𝕜} (ha : IsPer a) (i : Fin 3) : IsPer (SF.pd i a) := fun p =>
  ⟨SF.D_shift a (fun q => (ha q).1) _ p, SF.D_shift a (fun q => (ha q).2) _ p⟩

theorem IsPer.lap {a : SF3 𝕜} (ha : IsPer a) : IsPer (lap a) :=
  ((ha.pd 1).pd 1).add ((ha.pd 2).pd 2)

theorem IsPer.br {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) : IsPer (br a b) :=
  ((ha.pd 1).mul (hb.pd 2)).sub ((ha.pd 2).mul (hb.pd 1))

theorem IsPer.FF {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) : IsPer (FF a b) :=
  ((ha.lap.pd 0).add (ha.br ha.lap)).sub (hb.br hb.lap)

theorem IsPer.GG {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) : IsPer (GG a b) :=
  (hb.pd 0).add (ha.br hb)

theorem shift1 (t x y s : ℝ) : (![t, x, y] : Pt 3) + s • Pi.single 1 (1 : ℝ) = ![t, x + s, y] := by
  ext i; fin_cases i <;> simp

theorem shift2 (t x y s : ℝ) : (![t, x, y] : Pt 3) + s • Pi.single 2 (1 : ℝ) = ![t, x, y + s] := by
  ext i; fin_cases i <;> simp

theorem IsPer.p1 {a : SF3 𝕜} (ha : IsPer a) (t x y : ℝ) : a ![t, x + 2 * π, y] = a ![t, x, y] := by
  rw [← shift1]; exact (ha _).1

theorem IsPer.p2 {a : SF3 𝕜} (ha : IsPer a) (t x y : ℝ) : a ![t, x, y + 2 * π] = a ![t, x, y] := by
  rw [← shift2]; exact (ha _).2

/-! ### Partial derivatives as ordinary derivatives -/

theorem hasDerivAt_pd0 (a : SF3 𝕜) (t x y : ℝ) :
    HasDerivAt (fun s => a ![s, x, y]) (SF.pd 0 a ![t, x, y]) t := by
  have h1 : HasDerivAt (fun s : ℝ => (![s, x, y] : Pt 3)) (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hasDerivAt_const t x
    · simpa using hasDerivAt_const t y
  exact (a.differentiableAt ![t, x, y]).hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_pd1 (a : SF3 𝕜) (t x y : ℝ) :
    HasDerivAt (fun s => a ![t, s, y]) (SF.pd 1 a ![t, x, y]) x := by
  have h1 : HasDerivAt (fun s : ℝ => (![t, s, y] : Pt 3)) (Pi.single 1 1) x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const x t
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_const x y
  exact (a.differentiableAt ![t, x, y]).hasFDerivAt.comp_hasDerivAt x h1

theorem hasDerivAt_pd2 (a : SF3 𝕜) (t x y : ℝ) :
    HasDerivAt (fun s => a ![t, x, s]) (SF.pd 2 a ![t, x, y]) y := by
  have h1 : HasDerivAt (fun s : ℝ => (![t, x, s] : Pt 3)) (Pi.single 2 1) y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const y t
    · simpa using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y
  exact (a.differentiableAt ![t, x, y]).hasFDerivAt.comp_hasDerivAt y h1

theorem continuous_vec3 : Continuous (fun q : ℝ × ℝ × ℝ => (![q.1, q.2.1, q.2.2] : Pt 3)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

theorem contDiff_vec3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (![q.1, q.2.1, q.2.2] : Pt 3)) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd

/-! ### Integrals over the period cell -/

/-- `∫_{[0,2π]²} a(t, x) dx`. -/
def cellInt (a : SF3 𝕜) (t : ℝ) : 𝕜 :=
  ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), a ![t, x, y]

theorem cellInt_swap (a : SF3 𝕜) (t : ℝ) :
    cellInt a t = ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), a ![t, x, y] := by
  rw [cellInt]
  refine intervalIntegral_intervalIntegral_swap ?_
  have hc : Continuous (Function.uncurry fun x y : ℝ => a ![t, x, y]) :=
    a.continuous.comp (continuous_vec3.comp (Continuous.prodMk_right t))
  have := (hc.continuousOn (s := (uIcc 0 (2 * π)) ×ˢ (uIcc 0 (2 * π)))).integrableOn_compact
    (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)
  exact this.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem integral_pd2_eq_zero {a : SF3 𝕜} (ha : IsPer a) (t x : ℝ) :
    ∫ y in (0 : ℝ)..(2 * π), SF.pd 2 a ![t, x, y] = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => a ![t, x, y])
    (fun y _ => hasDerivAt_pd2 a t x y)]
  · have := ha.p2 t x 0
    rw [zero_add] at this
    rw [this, sub_self]
  · exact ((SF.pd 2 a).continuous.comp (continuous_vec3.comp
      (by fun_prop : Continuous fun y : ℝ => ((t, x, y) : ℝ × ℝ × ℝ)))).intervalIntegrable _ _

theorem integral_pd1_eq_zero {a : SF3 𝕜} (ha : IsPer a) (t y : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), SF.pd 1 a ![t, x, y] = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => a ![t, x, y])
    (fun x _ => hasDerivAt_pd1 a t x y)]
  · have := ha.p1 t 0 y
    rw [zero_add] at this
    rw [this, sub_self]
  · exact ((SF.pd 1 a).continuous.comp (continuous_vec3.comp
      (by fun_prop : Continuous fun x : ℝ => ((t, x, y) : ℝ × ℝ × ℝ)))).intervalIntegrable _ _

theorem cellInt_pd1 {a : SF3 𝕜} (ha : IsPer a) (t : ℝ) : cellInt (SF.pd 1 a) t = 0 := by
  rw [cellInt_swap]
  simp [integral_pd1_eq_zero ha]

theorem cellInt_pd2 {a : SF3 𝕜} (ha : IsPer a) (t : ℝ) : cellInt (SF.pd 2 a) t = 0 := by
  rw [cellInt]
  simp [integral_pd2_eq_zero ha]

theorem cellInt_add (a b : SF3 𝕜) (t : ℝ) : cellInt (a + b) t = cellInt a t + cellInt b t := by
  have hc : ∀ (c : SF3 𝕜) (x : ℝ), IntervalIntegrable (fun y => c ![t, x, y]) volume 0 (2 * π) :=
    fun c x => (c.continuous.comp (continuous_vec3.comp
      (by fun_prop : Continuous fun y : ℝ => ((t, x, y) : ℝ × ℝ × ℝ)))).intervalIntegrable _ _
  have hc2 : ∀ (c : SF3 𝕜), IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..(2 * π), c ![t, x, y])
      volume 0 (2 * π) := fun c => by
    refine Continuous.intervalIntegrable ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => c ![t, x, y])
      (c.continuous.comp (continuous_vec3.comp (Continuous.prodMk_right t))) _ _
  simp only [cellInt, coe_add, Pi.add_apply]
  rw [← intervalIntegral.integral_add (hc2 a) (hc2 b)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral.integral_add (hc a x) (hc b x)

theorem cellInt_neg (a : SF3 𝕜) (t : ℝ) : cellInt (-a) t = -cellInt a t := by
  simp [cellInt, intervalIntegral.integral_neg]

theorem cellInt_sub (a b : SF3 𝕜) (t : ℝ) : cellInt (a - b) t = cellInt a t - cellInt b t := by
  rw [sub_eq_add_neg, cellInt_add, cellInt_neg, sub_eq_add_neg]

/-! ### The forces have zero mean -/

theorem br_eq_div (a b : SF3 𝕜) : br a b = SF.pd 1 (a * SF.pd 2 b) - SF.pd 2 (a * SF.pd 1 b) := by
  simp only [br, pd_mul]
  rw [pd_comm 1 2 b]
  ring

theorem cellInt_br {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) (t : ℝ) : cellInt (br a b) t = 0 := by
  rw [br_eq_div, cellInt_sub, cellInt_pd1 (ha.mul (hb.pd 2)), cellInt_pd2 (ha.mul (hb.pd 1)), sub_zero]

theorem cellInt_FF {a b : SF3 𝕜} (ha : IsPer a) (hb : IsPer b) (t : ℝ) : cellInt (FF a b) t = 0 := by
  rw [FF, cellInt_sub, cellInt_add, cellInt_br ha ha.lap, cellInt_br hb hb.lap]
  have : SF.pd 0 (lap a) = SF.pd 1 (SF.pd 0 (SF.pd 1 a)) + SF.pd 2 (SF.pd 0 (SF.pd 2 a)) := by
    rw [lap, map_add, pd_comm 0 1, pd_comm 0 2]
  rw [this, cellInt_add, cellInt_pd1 ((ha.pd 1).pd 0), cellInt_pd2 ((ha.pd 2).pd 0)]
  simp

end MHD
