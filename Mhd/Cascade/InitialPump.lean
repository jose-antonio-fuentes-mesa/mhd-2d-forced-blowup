/-
The initial pump of the cascade (Section 2.4 of the paper):
`φ₀(t, x) = ½ η(t) L^{1/2} (x₁² + L^{-1/4} x₂²) χ(x)`, `ψ₀ = 0`, on the interval `[1, 2]`.
-/
import Mhd.Skeleton.Pump
import Mhd.Calc.Bounds
import Mhd.Cascade.Periodize

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- A function of time equal to `1` on `[3/4, 5/2]` and to `0` outside `(1/2, 3)`. -/
def etaT : SF ℝ ℝ :=
  ⟨fun t => Real.smoothTransition (4 * t - 2) * Real.smoothTransition (6 - 2 * t),
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))⟩

theorem etaT_apply (t : ℝ) :
    etaT t = Real.smoothTransition (4 * t - 2) * Real.smoothTransition (6 - 2 * t) := rfl

theorem etaT_eq_one {t : ℝ} (h1 : 3 / 4 ≤ t) (h2 : t ≤ 5 / 2) : etaT t = 1 := by
  rw [etaT_apply, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem etaT_eq_zero {t : ℝ} (h : t ≤ 1 / 2 ∨ 3 ≤ t) : etaT t = 0 := by
  rw [etaT_apply]
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 6 - 2 * t) (by linarith), mul_zero]

/-- The radial profile of the cut-off, as a function of `|x|²`. -/
def chiR : SF ℝ ℝ :=
  ⟨fun s => Real.smoothTransition (4 / 3 * (1 - s)),
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))⟩

/-- The cut-off `χ(x)`, equal to `1` for `|x| ≤ 1/2` and to `0` for `|x| ≥ 1`. -/
def chiX : SF3 ℝ := comp1 (X 1 ^ 2 + X 2 ^ 2) chiR

theorem chiX_apply (p : Pt 3) :
    chiX p = Real.smoothTransition (4 / 3 * (1 - (p 1 ^ 2 + p 2 ^ 2))) := rfl

theorem chiX_eq_one {p : Pt 3} (h : p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 4) : chiX p = 1 := by
  rw [chiX_apply, Real.smoothTransition.one_of_one_le (by linarith)]

theorem chiX_eq_zero {p : Pt 3} (h : 1 ≤ p 1 ^ 2 + p 2 ^ 2) : chiX p = 0 := by
  rw [chiX_apply, Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- The fixed functions `η χ x₁²` and `η χ x₂²`. -/
def f₀ (i : Fin 3) : SF3 ℝ := lift 0 etaT * chiX * X i ^ 2

theorem f₀_apply (i : Fin 3) (p : Pt 3) : f₀ i p = etaT (p 0) * chiX p * p i ^ 2 := rfl

theorem f₀_eq_zero (i : Fin 3) {p : Pt 3} (h : p 0 ≤ 1 / 2 ∨ 3 ≤ p 0 ∨ 1 ≤ p 1 ^ 2 + p 2 ^ 2) :
    f₀ i p = 0 := by
  rw [f₀_apply]
  rcases h with h | h | h
  · rw [etaT_eq_zero (Or.inl h)]; ring
  · rw [etaT_eq_zero (Or.inr h)]; ring
  · rw [chiX_eq_zero h]; ring

theorem hasCompactSupport_f₀ (i : Fin 3) : HasCompactSupport (⇑(f₀ i)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pt 3) 3) ?_
  intro p hp
  rw [Function.mem_support] at hp
  have h1 : ¬ (p 0 ≤ 1 / 2 ∨ 3 ≤ p 0 ∨ 1 ≤ p 1 ^ 2 + p 2 ^ 2) := fun h => hp (f₀_eq_zero i h)
  push Not at h1
  obtain ⟨a, b, c⟩ := h1
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  fin_cases j
  · constructor <;> simp <;> linarith
  · constructor <;> simp <;> nlinarith [sq_nonneg (p 2), sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]
  · constructor <;> simp <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2 - 1), sq_nonneg (p 2 + 1)]

/-- The stream function of the initial pump. -/
def phi₀ (L : ℝ) : SF3 ℝ := const (√L / 2) * (f₀ 1 + const (L ^ (-(1 / 4) : ℝ)) * f₀ 2)

theorem phi₀_eq_zero (L : ℝ) {p : Pt 3} (h : p 0 ≤ 1 / 2 ∨ 3 ≤ p 0 ∨ 1 ≤ p 1 ^ 2 + p 2 ^ 2) :
    phi₀ L p = 0 := by
  simp [phi₀, f₀_eq_zero _ h]

theorem evenX_phi₀ (L : ℝ) : EvenX (phi₀ L) := fun t x y => by
  simp [phi₀, f₀_apply, chiX_apply]

theorem suppX_phi₀ (L : ℝ) : SuppX (phi₀ L) := fun p hp => by
  refine phi₀_eq_zero L (Or.inr (Or.inr ?_))
  rcases hp with h | h
  · have : 1 < p 1 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 2)]
  · have : 1 < p 2 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 1)]

theorem sqrt_le_self' {L : ℝ} (h : 1 ≤ L) : √L ≤ L :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- The constants `A⁰_j`. -/
theorem exists_bound_phi₀ : ∃ A : ℕ → ℝ, (∀ j, 1 ≤ A j) ∧
    ∀ L : ℝ, 1 ≤ L → ∀ (w : List (Fin 3)) (p : Pt 3), |pdw w (phi₀ L) p| ≤ A w.length * L := by
  obtain ⟨A1, h1, hA1⟩ := exists_bound_of_hasCompactSupport (hasCompactSupport_f₀ 1)
  obtain ⟨A2, h2, hA2⟩ := exists_bound_of_hasCompactSupport (hasCompactSupport_f₀ 2)
  refine ⟨fun j => A1 j + A2 j, fun j => by linarith [h1 j, h2 j], fun L hL w p => ?_⟩
  rw [phi₀, pdw_const_mul, pdw_add, pdw_const_mul]
  simp only [coe_mul, coe_add, Pi.mul_apply, Pi.add_apply, const_apply]
  have a1 := hA1 w p
  have a2 := hA2 w p
  rw [Real.norm_eq_abs] at a1 a2
  have hs1 : 0 ≤ √L := Real.sqrt_nonneg L
  have hs2 : √L ≤ L := sqrt_le_self' hL
  have hr0 : 0 ≤ L ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hr1 : L ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have e1 : |pdw w (f₀ 1) p + L ^ (-(1 / 4) : ℝ) * pdw w (f₀ 2) p| ≤ A1 w.length + A2 w.length := by
    refine (abs_add_le _ _).trans (add_le_add a1 ?_)
    rw [abs_mul, abs_of_nonneg hr0]
    calc _ ≤ 1 * |pdw w (f₀ 2) p| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact a2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √L / 2)]
  have h3 := h1 w.length
  have h4 := h2 w.length
  calc √L / 2 * |pdw w (f₀ 1) p + L ^ (-(1 / 4) : ℝ) * pdw w (f₀ 2) p|
      ≤ L * (A1 w.length + A2 w.length) := by
        refine mul_le_mul (by linarith) e1 (abs_nonneg _) (by linarith)
    _ = _ := by ring

/-- The quadratic function which is equal to `φ₀` in the core. -/
def quad₀ (L : ℝ) : SF3 ℝ := const (√L / 2) * (X 1 ^ 2 + const (L ^ (-(1 / 4) : ℝ)) * X 2 ^ 2)

theorem phi₀_core (L : ℝ) {p : Pt 3} (h1 : 3 / 4 < p 0) (h2 : p 0 < 5 / 2)
    (h3 : p 1 ^ 2 + p 2 ^ 2 < 1 / 4) : ⇑(phi₀ L) =ᶠ[𝓝 p] ⇑(quad₀ L) := by
  have o1 : IsOpen {q : Pt 3 | 3 / 4 < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  have o2 : IsOpen {q : Pt 3 | q 0 < 5 / 2} := isOpen_lt (continuous_apply 0) continuous_const
  have o3 : IsOpen {q : Pt 3 | q 1 ^ 2 + q 2 ^ 2 < 1 / 4} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [o1.mem_nhds h1, o2.mem_nhds h2, o3.mem_nhds h3] with q q1 q2 q3
  replace q1 : 3 / 4 < q 0 := q1
  replace q2 : q 0 < 5 / 2 := q2
  replace q3 : q 1 ^ 2 + q 2 ^ 2 < 1 / 4 := q3
  simp [phi₀, quad₀, f₀_apply, etaT_eq_one q1.le q2.le, chiX_eq_one q3.le]

theorem pd11_quad₀ (L : ℝ) : SF.pd 1 (SF.pd 1 (quad₀ L)) = const (√L) := by
  have e : (const (√L) : SF3 ℝ) = 2 * const (√L / 2) := by
    rw [show (2 : SF3 ℝ) = const 2 from rfl, ← map_mul]; congr 1; ring
  rw [e]
  simp [quad₀, pow_two, pd_X]
  ring

theorem pd22_quad₀ (L : ℝ) :
    SF.pd 2 (SF.pd 2 (quad₀ L)) = const (√L * L ^ (-(1 / 4) : ℝ)) := by
  have e : (const (√L * L ^ (-(1 / 4) : ℝ)) : SF3 ℝ) =
      2 * const (√L / 2) * const (L ^ (-(1 / 4) : ℝ)) := by
    rw [show (2 : SF3 ℝ) = const 2 from rfl, ← map_mul, ← map_mul]; congr 1; ring
  rw [e]
  simp [quad₀, pow_two, pd_X]
  ring

theorem pd12_quad₀ (L : ℝ) : SF.pd 1 (SF.pd 2 (quad₀ L)) = 0 := by
  simp [quad₀, pow_two, pd_X]

theorem pd_phi₀_core (L : ℝ) {p : Pt 3} (h1 : 3 / 4 < p 0) (h2 : p 0 < 5 / 2)
    (h3 : p 1 ^ 2 + p 2 ^ 2 < 1 / 4) (i j : Fin 3) :
    SF.pd i (SF.pd j (phi₀ L)) p = SF.pd i (SF.pd j (quad₀ L)) p :=
  (pdw_congr_of_eventuallyEq (phi₀_core L h1 h2 h3) [i, j]).eq_of_nhds

/-- **The initial pump** is a pump of type `(L; 1/4, M, m)` on `[1, 2]` if `L` is large. -/
theorem isPump_phi₀ (M : ℝ) (m : ℕ) : ∃ L₁ : ℝ, 2 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
    IsPump L (1 / 4) M m 1 2 (phi₀ L) 0 := by
  obtain ⟨A, hA1, hA⟩ := exists_bound_phi₀
  have ht : Tendsto (fun L : ℝ => L ^ (3 / 8 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨L₂, hL₂⟩ := (ht.eventually_ge_atTop M).exists_forall_of_atTop
  set L₃ : ℝ := ∑ j ∈ Finset.range (m + 1), A j with hL₃
  refine ⟨max 5 (max L₂ L₃), le_max_of_le_left (by norm_num), fun L hL => ?_⟩
  have l5 : 5 ≤ L := (le_max_left _ _).trans hL
  have l2 : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have l3 : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have l0 : 0 < L := by linarith
  have l1 : 1 ≤ L := by linarith
  have hball : ∀ p : Pt 3, InBall (1 / L) p → p 1 ^ 2 + p 2 ^ 2 < 1 / 4 := by
    intro p hp
    refine lt_of_le_of_lt hp ?_
    have : 1 / L ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) l5
    have h0 : 0 < 1 / L := by positivity
    nlinarith
  have hs : 0 < √L := Real.sqrt_pos.2 l0
  have horg : ∀ t : ℝ, (org t) 1 ^ 2 + (org t) 2 ^ 2 < 1 / 4 := by
    intro t; simp [org]
  have hd : ∀ t ∈ Ioo (3 / 4 : ℝ) (5 / 2), strainD (phi₀ L) (√L) t = L ^ (-(1 / 4) : ℝ) := by
    intro t ht
    rw [strainD, pd_phi₀_core L (by simpa [org] using ht.1) (by simpa [org] using ht.2) (horg t),
      pd22_quad₀, const_apply]
    field_simp
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioo (3 / 4 : ℝ) (5 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd0 : 0 < L ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos l0 _
  have hsd : √L * √(L ^ (-(1 / 4) : ℝ)) = L ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul l0.le, ← Real.rpow_add l0]
    norm_num
  constructor
  · norm_num
  · exact evenX_phi₀ L
  · intro t x y; simp
  · intro p _ _; rfl
  · refine ⟨√L * (1 + L ^ (-(1 / 4) : ℝ)), by positivity, fun p hp hb => ?_⟩
    have h1 := hsub hp
    rw [lap, coe_add, Pi.add_apply, pd_phi₀_core L h1.1 h1.2 (hball p hb),
      pd_phi₀_core L h1.1 h1.2 (hball p hb), pd11_quad₀, pd22_quad₀, const_apply, const_apply]
    ring
  · intro w hw hi p _ _
    have hlen : 1 ≤ w.length := by
      obtain ⟨i, hi, _⟩ := hi
      exact List.length_pos_of_mem hi
    have hAL : A w.length ≤ L := by
      refine le_trans ?_ l3
      exact Finset.single_le_sum (f := A) (fun j _ => by linarith [hA1 j])
        (Finset.mem_range.2 (by omega))
    calc |pdw w (phi₀ L) p| ≤ A w.length * L := hA L l1 w p
      _ ≤ L * L := by gcongr
      _ = L ^ 2 := by ring
      _ ≤ L ^ (2 * w.length) := pow_le_pow_right₀ l1 (by omega)
  · refine ⟨√L, hs, sqrt_le_self' l1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [hd t (hsub ht), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le l1 (by norm_num)
    · intro t ht
      rw [hd t (hsub ht)]
    · intro t ht
      have h1 := hsub ht
      rw [strainE₁, pd_phi₀_core L (by simpa [org] using h1.1) (by simpa [org] using h1.2) (horg t),
        pd12_quad₀]
      simp only [coe_zero, Pi.zero_apply, mul_zero, neg_zero, abs_zero]
      positivity
    · intro t ht
      have h1 := hsub ht
      rw [strainE₂, pd_phi₀_core L (by simpa [org] using h1.1) (by simpa [org] using h1.2) (horg t),
        pd11_quad₀, const_apply, inv_mul_cancel₀ hs.ne', sub_self, abs_zero]
      norm_num
    · intro t ht
      have h1 : strainD (phi₀ L) (√L) =ᶠ[𝓝 t] fun _ => L ^ (-(1 / 4) : ℝ) := by
        filter_upwards [Ioo_mem_nhds (hsub ht).1 (hsub ht).2] with s hs using hd s hs
      rw [h1.deriv_eq, deriv_const, abs_zero, hd t (hsub ht)]
      positivity
    · intro t ht
      rw [hd t (hsub ht), hsd]
      exact Real.one_le_rpow l1 (by norm_num)
    · have : ∫ t in (1 : ℝ)..2, √L * √(strainD (phi₀ L) (√L) t) = L ^ (3 / 8 : ℝ) := by
        rw [intervalIntegral.integral_congr (g := fun _ => L ^ (3 / 8 : ℝ))]
        · simp; norm_num
        · intro t ht
          rw [uIcc_of_le (by norm_num)] at ht
          simp only [hd t (hsub ht), hsd]
      rw [this]
      exact hL₂ L l2

end MHD
