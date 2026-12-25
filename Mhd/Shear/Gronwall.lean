/-
Gronwall bounds and uniqueness for linear equations of second order `u'' = q u`.
-/
import Mhd.Shear.ODE
import Mathlib.Analysis.ODE.Gronwall

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem gronwallBound_le {δ K ε x : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ (δ + ε) * Real.exp (K * x) := by
  rw [gronwallBound_of_K_ne_0 (by linarith)]
  have h1 : 1 ≤ Real.exp (K * x) := Real.one_le_exp (by positivity)
  have h2 : ε / K ≤ ε := div_le_self hε hK
  have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * Real.exp (K * x) := by
    have : 0 ≤ ε / K := by positivity
    calc _ ≤ ε * (Real.exp (K * x) - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ _ := by nlinarith
  linarith

/-- **Gronwall bounds** for solutions of `u'' = q u + g`. -/
theorem ode2_bound {u q : SF ℝ ℂ} {s₀ R M δ ε : ℝ} (hs : |s₀| ≤ R) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hq : ∀ θ, |θ| ≤ R → ‖q θ‖ ≤ M) (h : ∀ θ, |θ| ≤ R → ‖d1 (d1 u) θ - q θ * u θ‖ ≤ ε)
    (h0 : ‖u s₀‖ ≤ δ) (h1 : ‖d1 u s₀‖ ≤ δ) {θ : ℝ} (hθ : |θ| ≤ R) :
    ‖u θ‖ ≤ (δ + ε) * Real.exp ((1 + M) * (2 * R)) ∧ ‖d1 u θ‖ ≤ (δ + ε) * Real.exp ((1 + M) * (2 * R)) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hs
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have hs' := abs_le.1 hs
  have hθ' := abs_le.1 hθ
  set f : ℝ → ℂ × ℂ := fun t => (u t, d1 u t) with hf
  have hfd : ∀ t, HasDerivAt f (d1 u t, d1 (d1 u) t) t := fun t =>
    (u.hasDerivAt t).prodMk ((d1 u).hasDerivAt t)
  have hbound : ∀ t, |t| ≤ R → ‖(d1 u t, d1 (d1 u) t)‖ ≤ (1 + M) * ‖f t‖ + ε := by
    intro t ht
    have n1 : ‖u t‖ ≤ ‖f t‖ := norm_fst_le (f t)
    have n2 : ‖d1 u t‖ ≤ ‖f t‖ := norm_snd_le (f t)
    have n0 := norm_nonneg (f t)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖d1 u t‖ ≤ _
      nlinarith
    · change ‖d1 (d1 u) t‖ ≤ _
      have e : d1 (d1 u) t = (d1 (d1 u) t - q t * u t) + q t * u t := by ring
      rw [e]
      calc _ ≤ ‖d1 (d1 u) t - q t * u t‖ + ‖q t‖ * ‖u t‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ε + M * ‖f t‖ := by gcongr; exacts [h t ht, hq t ht]
        _ ≤ _ := by nlinarith
  have hf0 : ‖f s₀‖ ≤ δ := by rw [Prod.norm_def]; exact max_le h0 h1
  have hexp : ∀ x, x ≤ 2 * R → Real.exp ((1 + M) * x) ≤ Real.exp ((1 + M) * (2 * R)) := fun x hx =>
    Real.exp_le_exp.2 (by gcongr)
  have key : ‖f θ‖ ≤ (δ + ε) * Real.exp ((1 + M) * (2 * R)) := by
    rcases le_total s₀ θ with hle | hle
    · have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := f)
        (f' := fun t => (d1 u t, d1 (d1 u) t)) (δ := δ) (K := 1 + M) (ε := ε) (a := s₀) (b := R)
        (fun t _ => (hfd t).continuousAt.continuousWithinAt) (fun t _ => (hfd t).hasDerivWithinAt) hf0
        (fun t ht => hbound t (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)) θ ⟨hle, hθ'.2⟩
      refine g.trans ((gronwallBound_le (by linarith) hε (by linarith)).trans ?_)
      gcongr; linarith
    · have hfd' : ∀ t, HasDerivAt (fun t => f (-t)) (-(d1 u (-t), d1 (d1 u) (-t))) t := fun t => by
        have h1 := (u.hasDerivAt (-t)).scomp t (hasDerivAt_neg' t)
        have h2 := ((d1 u).hasDerivAt (-t)).scomp t (hasDerivAt_neg' t)
        exact (h1.prodMk h2).congr_deriv (by simp)
      have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => f (-t))
        (f' := fun t => -(d1 u (-t), d1 (d1 u) (-t))) (δ := δ) (K := 1 + M) (ε := ε) (a := -s₀) (b := R)
        (fun t _ => (hfd' t).continuousAt.continuousWithinAt) (fun t _ => (hfd' t).hasDerivWithinAt)
        (by simpa using hf0)
        (fun t ht => by
          rw [norm_neg]
          exact hbound (-t) (by rw [abs_neg]; exact abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)) (-θ)
        ⟨by linarith, by linarith⟩
      simp only [neg_neg] at g
      refine g.trans ((gronwallBound_le (by linarith) hε (by linarith)).trans ?_)
      gcongr; linarith
  exact ⟨(norm_fst_le (f θ)).trans key, (norm_snd_le (f θ)).trans key⟩

/-- **Uniqueness** for `u'' = q u`. -/
theorem ode2_unique {u v q : SF ℝ ℂ} (hu : d1 (d1 u) = q * u) (hv : d1 (d1 v) = q * v) {s₀ : ℝ}
    (h0 : u s₀ = v s₀) (h1 : d1 u s₀ = d1 v s₀) : u = v := by
  have hw : d1 (d1 (u - v)) = q * (u - v) := by rw [map_sub, map_sub, hu, hv]; ring
  ext θ
  set R := max |s₀| |θ|
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    q.continuous.continuousOn
  have h2 := (ode2_bound (u := u - v) (q := q) (s₀ := s₀) (R := R) (M := max M 0) (δ := 0) (ε := 0)
    (le_max_left _ _) (le_max_right _ _) le_rfl
    (fun t ht => (hM t (abs_le.1 ht)).trans (le_max_left _ _))
    (fun t _ => by rw [hw]; simp) (by simp [h0]) (by rw [map_sub]; simp [h1]) (le_max_right _ _)).1
  rw [add_zero, zero_mul] at h2
  have h3 : (u - v) θ = 0 := norm_le_zero_iff.1 h2
  exact sub_eq_zero.1 h3

/-- The Wronskian identity. -/
theorem d1_wronskian {u v q q' : SF ℝ ℂ} (hu : d1 (d1 u) = q * u) (hv : d1 (d1 v) = q' * v) :
    d1 (d1 u * v - u * d1 v) = (q - q') * (u * v) := by
  have e : ∀ f g : SF ℝ ℂ, d1 (f * g) = f * d1 g + g * d1 f := fun f g => D_mul _ _ _
  rw [map_sub, e, e, hu, hv]; ring

end MHD
