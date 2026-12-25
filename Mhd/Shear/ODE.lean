/-
Linear equations of second order `u'' = q u` with smooth complex coefficients: existence.
-/
import Mhd.Shear.Profile
import TauCeti.Analysis.ODE.DysonSeries.ContDiff

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The operator `(u, v) ↦ (v, q u)`. -/
def opC (q : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod ((ContinuousLinearMap.mul ℝ ℂ q).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem opC_apply (q : ℂ) (v : ℂ × ℂ) : opC q v = (v.2, q * v.1) := rfl

theorem contDiff_opC : ContDiff ℝ ∞ opC := by
  have h1 : ContDiff ℝ ∞ (fun q : ℂ => (ContinuousLinearMap.mul ℝ ℂ q).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) :=
    (ContinuousLinearMap.contDiff (ContinuousLinearMap.mul ℝ ℂ)).clm_comp contDiff_const
  have h2 : opC = fun q => (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) +
      (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
        ((ContinuousLinearMap.mul ℝ ℂ q).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) := by
    funext q
    ext v <;> simp [opC]
  rw [h2]
  exact contDiff_const.add (contDiff_const.clm_comp h1)

/-- **Existence** for `u'' = q u`, `u(s₀) = α`, `u'(s₀) = β`. -/
theorem exists_ode2 (q : SF ℝ ℂ) (s₀ : ℝ) (α β : ℂ) :
    ∃ u : SF ℝ ℂ, d1 (d1 u) = q * u ∧ u s₀ = α ∧ d1 u s₀ = β := by
  set p : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun t => opC (q (t + s₀)) with hp
  have hs : ContDiff ℝ ∞ (fun t : ℝ => q (t + s₀)) := q.contDiff.comp (contDiff_id.add contDiff_const)
  have hpc : ContDiff ℝ ∞ p := contDiff_opC.comp hs
  set X := TauCeti.dysonSeriesLeft p with hX
  have hXd : ∀ t, HasDerivAt X (p t * X t) t := fun t =>
    TauCeti.hasDerivAt_dysonSeriesLeft hpc.continuous t
  have hXs : ContDiff ℝ ∞ X := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Function.uncurry fun (_ : ℝ) (t : ℝ) => p t) :=
      hpc.comp contDiff_snd
    have h2 := TauCeti.contDiff_parametric_dysonSeriesLeft h1
    exact h2.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have hr : ContDiff ℝ ∞ (fun t : ℝ => t - s₀) := contDiff_id.sub contDiff_const
  have hcol : ContDiff ℝ ∞ (fun t => X (t - s₀) (α, β)) := (hXs.comp hr).clm_apply contDiff_const
  set u : SF ℝ ℂ := ⟨fun t => (X (t - s₀) (α, β)).1, hcol.fst⟩ with hu
  set v : SF ℝ ℂ := ⟨fun t => (X (t - s₀) (α, β)).2, hcol.snd⟩ with hv
  have hd : ∀ t, HasDerivAt (fun t => X (t - s₀) (α, β)) (v t, q t * u t) t := by
    intro t
    have h2 := (hXd (t - s₀)).comp_sub_const t s₀
    refine (h2.clm_apply (hasDerivAt_const t (α, β))).congr_deriv ?_
    have : (p (t - s₀) * X (t - s₀)) (α, β) = p (t - s₀) (X (t - s₀) (α, β)) := rfl
    rw [map_zero, add_zero, this]
    simp only [hp, opC_apply, sub_add_cancel]
    rfl
  have h1 : d1 u = v := by
    ext t
    rw [d1_apply]
    exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  have h2 : d1 v = q * u := by
    ext t
    rw [d1_apply]
    exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  refine ⟨u, by rw [h1, h2], ?_, ?_⟩
  · change (X (s₀ - s₀) (α, β)).1 = α
    rw [sub_self]; simp [hX]
  · rw [h1]
    change (X (s₀ - s₀) (α, β)).2 = β
    rw [sub_self]; simp [hX]

end MHD
