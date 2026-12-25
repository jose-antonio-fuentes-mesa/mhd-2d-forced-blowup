import Mhd.Defs
import Mhd.Skeleton.OneStep
import Mhd.Cascade.Data

open Real Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace MHD

/-- **Theorem 1.1.** There are `T ∈ (0, 2]` and vector fields `f, g ∈ C^∞([0,T] × 𝕋²; ℝ²)`,
divergence free and with zero mean, such that the solution of (1.1) with zero initial data exists, is
unique, is `C^∞` on `[0,T) × 𝕋²`, and satisfies `‖ω(t)‖_∞ → ∞`, `‖j(t)‖_∞ → ∞` as `t ↑ T`, while
`u` and `B` stay bounded in `C^α` for every `α ∈ (0,1)`. -/
theorem mhd_blowup :
    ∃ (T : ℝ) (f g : ℝ → ℝ × ℝ → ℝ × ℝ), 0 < T ∧ T ≤ 2 ∧
      SmoothOn ∞ (Icc 0 T) f ∧ SmoothOn ∞ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, (∀ x, divg (f t) x = 0) ∧ ∀ x, divg (g t) x = 0) ∧
      (∀ t ∈ Icc 0 T, ZeroMean (f t) ∧ ZeroMean (g t)) ∧
      BlowsUpAt T f g 0 0 := by
  obtain ⟨T, f, g, u, B, p, T1, T2, sf, sg, hdiv, hmean, hsol, su, sB, sp, hearly, blu, blB, hol⟩ :=
    exists_blowup_solution one_step
  have h0 := hearly 0 ⟨le_rfl, by norm_num⟩
  exact ⟨T, f, g, by linarith, T2, sf, sg, hdiv, hmean, u, B, p, hsol, h0.1, h0.2, su, sB, sp,
    fun T' hT' u' B' p' hsol' hu' hB' t ht =>
      hsol'.unique (hsol.mono hT') (hu'.trans h0.1.symm) (hB'.trans h0.2.symm) t ht, blu, blB, hol⟩

/-- **Theorem 1.2 (arbitrary initial data).** For all divergence-free `u₀, B₀ ∈ C^∞(𝕋²; ℝ²)` there
are `T ∈ (0, 2]` and divergence-free forces `f, g ∈ C^∞([0,T] × 𝕋²; ℝ²)` such that the solution of
(1.1) with these initial data has all the properties of Theorem 1.1.  If `u₀` has zero mean, so does
`f`; if `B₀` has zero mean, so does `g`. -/
theorem mhd_blowup_data (u₀ B₀ : ℝ × ℝ → ℝ × ℝ)
    (hu : ContDiff ℝ ∞ u₀) (hup : Periodic2 u₀) (hud : ∀ x, divg u₀ x = 0)
    (hB : ContDiff ℝ ∞ B₀) (hBp : Periodic2 B₀) (hBd : ∀ x, divg B₀ x = 0) :
    ∃ (T : ℝ) (f g : ℝ → ℝ × ℝ → ℝ × ℝ), 0 < T ∧ T ≤ 2 ∧
      SmoothOn ∞ (Icc 0 T) f ∧ SmoothOn ∞ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, (∀ x, divg (f t) x = 0) ∧ ∀ x, divg (g t) x = 0) ∧
      (ZeroMean u₀ → ∀ t ∈ Icc 0 T, ZeroMean (f t)) ∧
      (ZeroMean B₀ → ∀ t ∈ Icc 0 T, ZeroMean (g t)) ∧
      BlowsUpAt T f g u₀ B₀ := by
  obtain ⟨T, f, g, u, B, p, T1, T2, sf, sg, hdiv, m1, m2, hsol, h1, h2, su, sB, sp, blu, blB, hol⟩ :=
    exists_blowup_solution_data one_step u₀ B₀ hu hup hud hB hBp hBd
  exact ⟨T, f, g, T1, T2, sf, sg, hdiv, m1, m2, u, B, p, hsol, h1, h2, su, sB, sp,
    fun T' hT' u' B' p' hsol' hu' hB' t ht =>
      hsol'.unique (hsol.mono hT') (hu'.trans h1.symm) (hB'.trans h2.symm) t ht, blu, blB, hol⟩

end MHD
