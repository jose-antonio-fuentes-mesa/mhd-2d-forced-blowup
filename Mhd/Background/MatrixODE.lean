/-
Smooth solutions of linear systems of two equations `Ψ' = A(t) Ψ`, from the Dyson series of TauCeti.
-/
import Mhd.Param.Config
import TauCeti.Analysis.ODE.DysonSeries.ContDiff

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The operator on `ℝ²` with matrix `(a, b; c, d)`. -/
def opM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  a • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  b • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
  c • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  d • (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem opM_apply (a b c d : ℝ) (v : ℝ × ℝ) : opM a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  simp [opM]

/-- **Existence of the fundamental matrix.** -/
theorem exists_fundamental (A : Fin 2 → Fin 2 → SF ℝ ℝ) (s₀ : ℝ) : ∃ Ψ : Fin 2 → Fin 2 → SF ℝ ℝ,
    (∀ t i j, d1 (Ψ i j) t = ∑ l, A i l t * Ψ l j t) ∧ ∀ i j, Ψ i j s₀ = if i = j then 1 else 0 := by
  set p : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t =>
    opM (A 0 0 (t + s₀)) (A 0 1 (t + s₀)) (A 1 0 (t + s₀)) (A 1 1 (t + s₀)) with hp
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t + s₀) := contDiff_id.add contDiff_const
  have hpc : ContDiff ℝ ∞ p := by
    have h := fun i j => (A i j).contDiff.comp hs
    exact ((((h 0 0).smul contDiff_const).add ((h 0 1).smul contDiff_const)).add
      ((h 1 0).smul contDiff_const)).add ((h 1 1).smul contDiff_const)
  set X := TauCeti.dysonSeriesLeft p with hX
  have hXd : ∀ t, HasDerivAt X (p t * X t) t := fun t =>
    TauCeti.hasDerivAt_dysonSeriesLeft hpc.continuous t
  have hXs : ContDiff ℝ ∞ X := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Function.uncurry fun (_ : ℝ) (t : ℝ) => p t) :=
      hpc.comp contDiff_snd
    have h2 := TauCeti.contDiff_parametric_dysonSeriesLeft h1
    exact h2.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have hr : ContDiff ℝ ∞ (fun t : ℝ => t - s₀) := contDiff_id.sub contDiff_const
  -- the columns
  set e : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)] with he
  have hcol : ∀ j, ContDiff ℝ ∞ (fun t => X (t - s₀) (e j)) := fun j =>
    (hXs.comp hr).clm_apply contDiff_const
  set Ψ : Fin 2 → Fin 2 → SF ℝ ℝ := fun i j =>
    ![⟨fun t => (X (t - s₀) (e j)).1, (hcol j).fst⟩, ⟨fun t => (X (t - s₀) (e j)).2, (hcol j).snd⟩] i
    with hΨ
  refine ⟨Ψ, ?_, ?_⟩
  · intro t i j
    have h1 : HasDerivAt (fun t => X (t - s₀) (e j)) ((p (t - s₀) * X (t - s₀)) (e j)) t := by
      have h2 := (hXd (t - s₀)).comp_sub_const t s₀
      exact (h2.clm_apply (hasDerivAt_const t (e j))).congr_deriv (by simp)
    have h3 : (p (t - s₀) * X (t - s₀)) (e j) =
        (A 0 0 t * (X (t - s₀) (e j)).1 + A 0 1 t * (X (t - s₀) (e j)).2,
          A 1 0 t * (X (t - s₀) (e j)).1 + A 1 1 t * (X (t - s₀) (e j)).2) := by
      change p (t - s₀) (X (t - s₀) (e j)) = _
      simp only [hp, opM_apply, sub_add_cancel]
    rw [h3] at h1
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
    have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
    rw [d1_apply, Fin.sum_univ_two]
    fin_cases i
    · exact hf.deriv
    · exact hg.deriv
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hΨ, hX, he]

/-- The determinant is constant if the trace of the matrix vanishes. -/
theorem det_const {A Ψ : Fin 2 → Fin 2 → SF ℝ ℝ} {s₀ : ℝ}
    (h : ∀ t i j, d1 (Ψ i j) t = ∑ l, A i l t * Ψ l j t)
    (h0 : ∀ i j, Ψ i j s₀ = if i = j then 1 else 0) (htr : ∀ t, A 0 0 t + A 1 1 t = 0) (t : ℝ) :
    Ψ 0 0 t * Ψ 1 1 t - Ψ 0 1 t * Ψ 1 0 t = 1 := by
  have hd : ∀ t, HasDerivAt (fun t => Ψ 0 0 t * Ψ 1 1 t - Ψ 0 1 t * Ψ 1 0 t) 0 t := by
    intro t
    have h1 := (((Ψ 0 0).hasDerivAt t).mul ((Ψ 1 1).hasDerivAt t)).sub
      (((Ψ 0 1).hasDerivAt t).mul ((Ψ 1 0).hasDerivAt t))
    refine h1.congr_deriv ?_
    simp only [h, Fin.sum_univ_two]
    linear_combination (Ψ 0 0 t * Ψ 1 1 t - Ψ 0 1 t * Ψ 1 0 t) * htr t
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s₀
  rw [this]
  simp [h0]

end MHD
