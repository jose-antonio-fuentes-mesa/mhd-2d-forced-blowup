/-
Smoothness up to the final time.  If the derivatives of every order of a sequence of smooth functions
converge, uniformly for `t ≤ T`, then the limit is a smooth function on the closed set `{t ≤ T}`; by
Seeley's extension theorem it is there equal to a function which is smooth on the whole space.
-/
import Mhd.Calc.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- A sequence with summable increments converges uniformly. -/
theorem exists_tendstoUniformlyOn {X F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {g : ℕ → X → F} {s : Set X} {N : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (h : ∀ n ≥ N, ∀ x ∈ s, ‖g (n + 1) x - g n x‖ ≤ u n) :
    ∃ G : X → F, TendstoUniformlyOn g G atTop s := by
  have hu' : Summable fun n => u (n + N) := (summable_nat_add_iff N).2 hu
  have h1 := tendstoUniformlyOn_tsum_nat (f := fun n x => g (n + N + 1) x - g (n + N) x) (s := s) hu'
    fun n x hx => h (n + N) (by omega) x hx
  refine ⟨fun x => g N x + ∑' n, (g (n + N + 1) x - g (n + N) x), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1 ε hε)
  refine eventually_atTop.2 ⟨n₀ + N, fun n hn x hx => ?_⟩
  have h2 := hn₀ (n - N) (by omega) x hx
  have h3 : ∑ i ∈ Finset.range (n - N), (g (i + N + 1) x - g (i + N) x) = g n x - g N x := by
    have := Finset.sum_range_sub (fun i => g (i + N) x) (n - N)
    simp only [add_right_comm _ 1 N, Nat.zero_add] at this
    rw [this]
    congr 2; omega
  rw [h3, dist_eq_norm] at h2
  rw [dist_eq_norm]
  convert h2 using 2
  abel

variable {n : ℕ}

theorem exists_contDiffOn_limit {a : ℕ → SF (Pt 3) ℝ} {T : ℝ}
    (h : ∀ w : List (Fin 3), ∃ (N : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ n ≥ N, ∀ p : Pt 3, p 0 ≤ T → |pdw w (a (n + 1) - a n) p| ≤ u n) :
    ∃ f : Pt 3 → ℝ, ContDiffOn ℝ ∞ f {p : Pt 3 | p 0 ≤ T} ∧
      ∀ p : Pt 3, p 0 ≤ T → Tendsto (fun n => a n p) atTop (𝓝 (f p)) := by
  classical
  set H : Set (Pt 3) := {p : Pt 3 | p 0 ≤ T} with hH
  -- uniform convergence of the derivatives of order `m`
  have h1 : ∀ m : ℕ, ∃ G : Pt 3 → (Pt 3 [×m]→L[ℝ] ℝ),
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (⇑(a n))) G atTop H := by
    intro m
    choose N u hu hb using h
    set W := (finite_words 3 m).toFinset with hW
    refine exists_tendstoUniformlyOn (N := W.sup N) (u := fun n => (3 : ℝ) ^ m * ∑ w ∈ W, |u w n|)
      ((summable_sum fun w _ => (hu w).abs).mul_left _) ?_
    intro n hn x hx
    have e : iteratedFDeriv ℝ m (⇑(a (n + 1))) x - iteratedFDeriv ℝ m (⇑(a n)) x =
        iteratedFDeriv ℝ m (⇑(a (n + 1) - a n)) x := by
      rw [coe_sub, iteratedFDeriv_sub_apply]
      · exact ((a (n + 1)).contDiff.of_le (by simp)).contDiffAt
      · exact ((a n).contDiff.of_le (by simp)).contDiffAt
    rw [e]
    have := SF.norm_iteratedFDeriv_le (a (n + 1) - a n) (m := m) (x := x)
      (C := ∑ w ∈ W, |u w n|) fun w hw => by
        have hwW : w ∈ W := by simp [hW, hw]
        have h2 := hb w n ((Finset.le_sup (f := N) hwW).trans hn) x hx
        have h3 : |u w n| ≤ ∑ w ∈ W, |u w n| :=
          Finset.single_le_sum (f := fun w => |u w n|) (fun _ _ => abs_nonneg _) hwW
        rw [Real.norm_eq_abs]
        exact h2.trans ((le_abs_self _).trans h3)
    exact_mod_cast this
  choose G hG using h1
  have hconv : Convex ℝ H := by
    have : H = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) ⁻¹' Iic T := rfl
    rw [this]
    exact (convex_Iic T).linear_preimage _
  set f : Pt 3 → ℝ := fun x => G 0 x 0 with hf
  have hlim : ∀ x ∈ H, Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
    intro x hx
    have := ((continuous_eval_const (0 : Fin 0 → Pt 3)).tendsto (G 0 x)).comp ((hG 0).tendsto_at hx)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have hT : HasFTaylorSeriesUpToOn ∞ f (fun x m => G m x) H := by
    refine HasFTaylorSeriesUpToOn.of_tendstoLocallyUniformlyOn_of_convex (𝕜 := ℝ)
      (fun x hx => ⟨H, subset_rfl, hconv, self_mem_nhdsWithin⟩)
      (fᵢ := fun n => ⇑(a n)) (qᵢ := fun n x m => iteratedFDeriv ℝ m (⇑(a n)) x)
      (fun n => ?_) (fun m _ => (hG m).tendstoLocallyUniformlyOn) hlim
    have h2 : HasFTaylorSeriesUpTo ∞ (⇑(a n)) (ftaylorSeries ℝ (⇑(a n))) :=
      (a n).contDiff.ftaylorSeries
    exact h2.hasFTaylorSeriesUpToOn H
  exact ⟨f, hT.contDiffOn, hlim⟩

/-- **The limit is smooth up to time `T`.** -/
theorem exists_limit {a : ℕ → SF (Pt 3) ℝ} {T : ℝ}
    (h : ∀ w : List (Fin 3), ∃ (N : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ n ≥ N, ∀ p : Pt 3, p 0 ≤ T → |pdw w (a (n + 1) - a n) p| ≤ u n) :
    ∃ f : SF (Pt 3) ℝ, ∀ p : Pt 3, p 0 ≤ T → Tendsto (fun n => a n p) atTop (𝓝 (f p)) := by
  obtain ⟨f, hf, hlim⟩ := exists_contDiffOn_limit h
  -- the change of variables `(s, x) ↦ (-s, x)`
  have hc : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (![-q.1, q.2.1, q.2.2] : Pt 3)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.neg
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun q : ℝ × (ℝ × ℝ) => f ![-q.1, q.2.1, q.2.2])
      (Ici (-T) ×ˢ univ) :=
    hf.comp hc.contDiffOn fun q hq => by
      have h2 : -T ≤ q.1 := hq.1
      change -q.1 ≤ T
      linarith
  obtain ⟨g, hg, hgf⟩ := TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_Ici_prod h1
  have hc' : ContDiff ℝ ∞ (fun p : Pt 3 => ((-p 0, (p 1, p 2)) : ℝ × (ℝ × ℝ))) :=
    (X 0).contDiff.neg.prodMk ((X 1).contDiff.prodMk (X 2).contDiff)
  refine ⟨⟨fun p => g (-p 0, (p 1, p 2)), hg.comp hc'⟩, fun p hp => ?_⟩
  have h2 := hgf (show ((-p 0, (p 1, p 2)) : ℝ × (ℝ × ℝ)) ∈ Ici (-T) ×ˢ univ from
    ⟨neg_le_neg hp, mem_univ _⟩)
  have h3 : (![-(-p 0), p 1, p 2] : Pt 3) = p := by
    ext i; fin_cases i <;> simp
  simp only [h3] at h2
  rw [coe_mk, h2]
  exact hlim p hp

end MHD
