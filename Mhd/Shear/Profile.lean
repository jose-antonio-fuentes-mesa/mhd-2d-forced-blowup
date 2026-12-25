/-
The profile `W₀` of Section 7.1 of the paper, and its primitives `U₀` and `φ⁰`.
-/
import Mhd.Stage1.Gain

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

theorem contDiff_primR₂ (f : SF ℝ 𝕜) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, f s) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Function.uncurry fun (_ : ℝ) (s : ℝ) => f s) := by
    have := f.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    exact this
  exact intervalIntegral.contDiff_parametric_primitive_of_contDiff h 0

theorem contDiff_primR (f : SF ℝ 𝕜) : ContDiff ℝ ∞ (fun x : ℝ => ∫ s in (0 : ℝ)..x, f s) := by
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => (x, x)) := contDiff_id.prodMk contDiff_id
  have h3 := (contDiff_primR₂ f).comp h2
  exact h3

/-- The primitive `x ↦ ∫_0^x f` of a function of one variable. -/
def primR (f : SF ℝ 𝕜) : SF ℝ 𝕜 := ⟨fun x => ∫ s in (0 : ℝ)..x, f s, contDiff_primR f⟩

theorem primR_apply (f : SF ℝ 𝕜) (x : ℝ) : primR f x = ∫ s in (0 : ℝ)..x, f s := rfl

theorem d1_primR (f : SF ℝ 𝕜) : d1 (primR f) = f := by
  ext x
  rw [d1_apply]
  exact (intervalIntegral.integral_hasDerivAt_right (f.continuous.intervalIntegrable _ _)
    (f.continuous.stronglyMeasurableAtFilter _ _) f.continuous.continuousAt).deriv

theorem primR_zero (f : SF ℝ 𝕜) : primR f 0 = 0 := intervalIntegral.integral_same

/-- The profile `W₀`: even, `1` on `[-2, 2]`, `0` if `|θ| ≥ 3`, nonincreasing on `[2, 3]`. -/
def W0 : SF ℝ ℝ := cut 2 3
/-- `U₀ = ∫_0^θ W₀`. -/
def U0 : SF ℝ ℝ := primR W0
/-- `φ⁰ = ∫_0^θ U₀`. -/
def phi0 : SF ℝ ℝ := primR U0

theorem d1_U0 : d1 U0 = W0 := d1_primR _
theorem d1_phi0 : d1 phi0 = U0 := d1_primR _

theorem W0_one {θ : ℝ} (h : |θ| ≤ 2) : W0 θ = 1 := cut_eq_one (by norm_num) (by norm_num) h
theorem W0_zero {θ : ℝ} (h : 3 ≤ |θ|) : W0 θ = 0 := cut_eq_zero (by norm_num) (by norm_num) h
theorem W0_nonneg (θ : ℝ) : 0 ≤ W0 θ := cut_nonneg _ _ _
theorem W0_le_one (θ : ℝ) : W0 θ ≤ 1 := cut_le_one _ _ _
theorem W0_neg (θ : ℝ) : W0 (-θ) = W0 θ := cut_neg _ _ _

theorem U0_neg (θ : ℝ) : U0 (-θ) = -U0 θ := by
  change (∫ s in (0 : ℝ)..-θ, W0 s) = -∫ s in (0 : ℝ)..θ, W0 s
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ) (fun s => W0 s)
  simp only [W0_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

theorem phi0_neg (θ : ℝ) : phi0 (-θ) = phi0 θ := by
  change (∫ s in (0 : ℝ)..-θ, U0 s) = ∫ s in (0 : ℝ)..θ, U0 s
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ) (fun s => U0 s)
  simp only [U0_neg, neg_zero, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm, ← h, neg_neg]

theorem abs_U0_le (θ : ℝ) : |U0 θ| ≤ |θ| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := 1)
    (f := fun s => W0 s) fun s _ => by
      rw [Real.norm_of_nonneg (W0_nonneg s)]; exact W0_le_one s
  rw [one_mul, sub_zero] at h
  exact h

theorem abs_phi0_le (θ : ℝ) : |phi0 θ| ≤ |θ| * |θ| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := |θ|)
    (f := fun s => U0 s) fun s hs => by
      refine (abs_U0_le s).trans ?_
      rcases le_total 0 θ with h0 | h0
      · rw [uIoc_of_le h0] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [uIoc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
  rw [sub_zero] at h
  exact h

/-- All the derivatives of the cut-off `W₀` are bounded. -/
theorem exists_bound_W0 (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |itd n W0 x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (itd n W0).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-3 : ℝ) 3
  · exact (hB x hx).trans (le_max_left _ _)
  · have h3 : 3 < |x| := by
      by_contra h
      rw [not_lt, abs_le] at h
      exact hx h
    have ho : IsOpen {y : ℝ | 3 < |y|} := isOpen_lt continuous_const continuous_abs
    have e : ⇑W0 =ᶠ[𝓝 x] ⇑(const 0 : SF ℝ ℝ) := by
      filter_upwards [ho.mem_nhds h3] with y hy
      exact W0_zero (le_of_lt hy)
    rw [(itd_congr e n).eq_of_nhds]
    have : itd n (const 0 : SF ℝ ℝ) x = 0 := by
      cases n with
      | zero => rfl
      | succ n => rw [itd_const_succ]; rfl
    rw [this, abs_zero]; exact le_max_right _ _

/-- The derivatives of `φ⁰` on `|θ| ≤ L`. -/
theorem phi0_bound {k : ℕ} (n : ℕ) :
    ∃ N : ℕ, ∀ᶠ C in ev k, ∀ θ, |θ| ≤ C.L → |itd n phi0 θ| ≤ C.L ^ N := by
  rcases n with _ | _ | n
  · refine ⟨2, Eventually.of_forall fun C θ hθ => (abs_phi0_le θ).trans ?_⟩
    have := C.L_pos
    calc |θ| * |θ| ≤ C.L * C.L := by gcongr
      _ = _ := by ring
  · refine ⟨1, Eventually.of_forall fun C θ hθ => ?_⟩
    rw [itd_succ', d1_phi0, pow_one]
    exact (abs_U0_le θ).trans hθ
  · obtain ⟨B, _, hB⟩ := exists_bound_W0 n
    refine ⟨1, ?_⟩
    filter_upwards [ev_const_le_L B] with C hC θ _
    rw [itd_succ', d1_phi0, itd_succ', d1_U0, pow_one]
    exact (hB θ).trans hC

end MHD
