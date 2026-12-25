/-
Section 2.4 of the paper: Theorem 1.1 follows from the one-step proposition.
-/
import Mhd.Cascade.HalfSpaceLimit
import Mhd.Cascade.Glue
import Mhd.Cascade.Poisson
import Mhd.Cascade.Uniqueness
import Mhd.Cascade.BlowUp
import Mhd.Cascade.Holder

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### Local equality of the forces -/

theorem pd_congr {a a' : SF3 ℝ} {p : Pt 3} (h : ⇑a =ᶠ[𝓝 p] ⇑a') (i : Fin 3) :
    ⇑(SF.pd i a) =ᶠ[𝓝 p] ⇑(SF.pd i a') := D_congr_of_eventuallyEq h _

theorem FF_eq_zero_of_local {a b : SF3 ℝ} {p : Pt 3} (ha : ⇑a =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ))
    (hb : ⇑b =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ)) : FF a b p = 0 := by
  have z : ∀ i : Fin 3, SF.pd i (0 : SF3 ℝ) = 0 := fun i => map_zero _
  have h1 := fun i => (pd_congr ha i).eq_of_nhds
  have h2 := fun i => (pd_congr hb i).eq_of_nhds
  simp only [z] at h1 h2
  have h3 := (pd_congr (pd_congr (pd_congr ha 1) 1) 0).eq_of_nhds
  have h4 := (pd_congr (pd_congr (pd_congr ha 2) 2) 0).eq_of_nhds
  simp only [z] at h3 h4
  simp only [FF, br, lap, map_add, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    h1, h2, h3, h4]
  simp

theorem GG_eq_zero_of_local {a b : SF3 ℝ} {p : Pt 3} (ha : ⇑a =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ))
    (hb : ⇑b =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ)) : GG a b p = 0 := by
  have z : ∀ i : Fin 3, SF.pd i (0 : SF3 ℝ) = 0 := fun i => map_zero _
  have h1 := fun i => (pd_congr ha i).eq_of_nhds
  have h2 := fun i => (pd_congr hb i).eq_of_nhds
  simp only [z] at h1 h2
  simp only [GG, br, coe_add, coe_sub, coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h1, h2]
  simp

/-! ### A cut-off in `x` -/

/-- A function of one variable equal to `1` for `|s| ≤ 1` and to `0` for `|s| ≥ 2`. -/
def cut1 : SF ℝ ℝ := ⟨fun s => Real.smoothTransition (2 - s ^ 2),
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))⟩

/-- The cut-off `cut1(x₁) cut1(x₂)`. -/
def cutX : SF3 ℝ := lift 1 cut1 * lift 2 cut1

theorem cutX_eq_one {p : Pt 3} (h1 : |p 1| ≤ 1) (h2 : |p 2| ≤ 1) : cutX p = 1 := by
  have e : ∀ s : ℝ, |s| ≤ 1 → cut1 s = 1 := fun s hs => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith
  rw [cutX, coe_mul, Pi.mul_apply, lift_apply, lift_apply, e _ h1, e _ h2, one_mul]

theorem suppX_cutX : SuppX cutX := by
  have e : ∀ s : ℝ, 2 < |s| → cut1 s = 0 := fun s hs => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 < s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith
  intro p hp
  rw [cutX, coe_mul, Pi.mul_apply, lift_apply, lift_apply]
  rcases hp with h | h
  · rw [e _ h, zero_mul]
  · rw [e _ h, mul_zero]

namespace Casc

variable {K : StepConsts} {A0 : ℕ → ℝ} {S : ℕ → St} (h : Casc K A0 S)

include h

theorem φ_local_zero {n : ℕ} {p : Pt 3} (hp : 1 < |p 1| ∨ 1 < |p 2|) :
    ⇑(S n).φ =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ) := by
  have ho : IsOpen {q : Pt 3 | 1 < |q 1| ∨ 1 < |q 2|} := by
    have h1 : IsOpen {p : Pt 3 | 1 < |p 1|} := isOpen_lt continuous_const (continuous_apply (1 : Fin 3)).abs
    have h2 : IsOpen {p : Pt 3 | 1 < |p 2|} := isOpen_lt continuous_const (continuous_apply (2 : Fin 3)).abs
    exact h1.union h2
  filter_upwards [ho.mem_nhds hp] with q hq using h.φ_eq_zero hq

theorem ψ_local_zero {n : ℕ} {p : Pt 3} (hp : 1 < |p 1| ∨ 1 < |p 2|) :
    ⇑(S n).ψ =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ) := by
  have ho : IsOpen {q : Pt 3 | 1 < |q 1| ∨ 1 < |q 2|} := by
    have h1 : IsOpen {p : Pt 3 | 1 < |p 1|} := isOpen_lt continuous_const (continuous_apply (1 : Fin 3)).abs
    have h2 : IsOpen {p : Pt 3 | 1 < |p 2|} := isOpen_lt continuous_const (continuous_apply (2 : Fin 3)).abs
    exact h1.union h2
  filter_upwards [ho.mem_nhds hp] with q hq using h.ψ_eq_zero hq

/-- The increments of the forces are summable with all their derivatives. -/
theorem forces_summable {T : ℝ} (hT : ∀ n, T ≤ (S n).e) (w : List (Fin 3)) :
    ∃ (N : ℕ) (u : ℕ → ℝ), Summable u ∧ ∀ n ≥ N, ∀ p : Pt 3, p 0 ≤ T →
      |pdw w (FF (S (n + 1)).φ (S (n + 1)).ψ - FF (S n).φ (S n).ψ) p| ≤ u n ∧
      |pdw w (GG (S (n + 1)).φ (S (n + 1)).ψ - GG (S n).φ (S n).ψ) p| ≤ u n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.tendsto_k.eventually_ge_atTop w.length)
  refine ⟨N, fun n => ((S n).L)⁻¹, h.summable_L_inv, fun n hn p hp => ?_⟩
  have h1 := (h.next n).layer.forces w (hN n hn) p (hp.trans (hT _))
  rw [add_sub_cancel, add_sub_cancel] at h1
  have a1 := abs_nonneg (pdw w (FF (S (n + 1)).φ (S (n + 1)).ψ - FF (S n).φ (S n).ψ) p)
  have a2 := abs_nonneg (pdw w (GG (S (n + 1)).φ (S (n + 1)).ψ - GG (S n).φ (S n).ψ) p)
  constructor <;> linarith

theorem φ_eqLt {m n : ℕ} (hmn : n ≤ m) : EqLt (S n).b (S m).φ (S n).φ :=
  fun _ hp => h.φ_stable hmn (Or.inl hp.le)

theorem ψ_eqLt {m n : ℕ} (hmn : n ≤ m) : EqLt (S n).b (S m).ψ (S n).ψ :=
  fun _ hp => h.ψ_stable hmn (Or.inl hp.le)

omit h in
theorem perEqLt {a a' : SF3 ℝ} {b : ℝ} (ha : SuppX a) (ha' : SuppX a') (he : EqLt b a a') :
    EqLt b (perx a) (perx a') := fun p hp => by
  rw [perx_apply ha, perx_apply ha']; exact he _ (by simpa using hp)

omit h in
/-- The limit of a sequence of functions built from `φ_n, ψ_n`, extended smoothly and periodically. -/
theorem exists_force {T : ℝ} (hb : ∀ n, (S n).b < T) (A : ℕ → SF3 ℝ)
    (hA : ∀ m n, n ≤ m → EqLt (S n).b (A m) (A n))
    (hz : ∀ n, ∀ p : Pt 3, (1 < |p 1| ∨ 1 < |p 2|) → A n p = 0)
    (hs : ∀ w : List (Fin 3), ∃ (N : ℕ) (u : ℕ → ℝ), Summable u ∧
      ∀ n ≥ N, ∀ p : Pt 3, p 0 ≤ T → |pdw w (A (n + 1) - A n) p| ≤ u n) :
    ∃ F : SF3 ℝ, IsPer F ∧ ∀ n, EqLt (S n).b F (perx (A n)) := by
  obtain ⟨f, hf⟩ := exists_limit hs
  have hsupp : SuppX (cutX * f) := suppX_cutX.mul_right f
  refine ⟨perx (cutX * f), isPer_per _, fun n p hp => ?_⟩
  have hAs : SuppX (A n) := fun q hq =>
    hz n q (hq.imp (fun h1 => by linarith) fun h1 => by linarith)
  rw [perx_apply hsupp, perx_apply hAs]
  set q : Pt 3 := ![p 0, wrap (p 1), wrap (p 2)] with hq
  have hq0 : q 0 < (S n).b := by simpa [hq] using hp
  have h1 : f q = A n q := by
    refine tendsto_nhds_unique (hf q (hq0.le.trans (hb n).le)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hA m n hm q hq0).symm
  rw [coe_mul, Pi.mul_apply, h1]
  by_cases hout : 1 < |q 1| ∨ 1 < |q 2|
  · rw [hz n q hout, mul_zero]
  · push Not at hout
    rw [cutX_eq_one hout.1 hout.2, one_mul]

end Casc

/-- **Theorem 1.1 from the one-step proposition**, with the additional information that the solution
vanishes for `t < 1/2`, which is used in the proof of Theorem 1.2. -/
theorem exists_blowup_solution (H : ∀ k, 2 ≤ k → OneStep k) :
    ∃ (T : ℝ) (f g u B : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ → ℝ × ℝ → ℝ), 1 < T ∧ T ≤ 2 ∧
      SmoothOn ∞ (Icc 0 T) f ∧ SmoothOn ∞ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, (∀ x, divg (f t) x = 0) ∧ ∀ x, divg (g t) x = 0) ∧
      (∀ t ∈ Icc 0 T, ZeroMean (f t) ∧ ZeroMean (g t)) ∧
      IsSolution T f g u B p ∧
      SmoothOn ∞ (Ico 0 T) u ∧ SmoothOn ∞ (Ico 0 T) B ∧ SmoothOn ∞ (Ico 0 T) p ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 2), u t = 0 ∧ B t = 0) ∧
      Tendsto (fun t => supNorm (curl (u t))) (𝓝[<] T) (𝓝 ⊤) ∧
      Tendsto (fun t => supNorm (curl (B t))) (𝓝[<] T) (𝓝 ⊤) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T, HolderBound α C (u t) ∧ HolderBound α C (B t) := by
  obtain ⟨K, A0, S, h1, h2, h3, h4⟩ := exists_cascade H
  have h : Casc K A0 S := ⟨h1, h2, h3, h4⟩
  obtain ⟨T, T1, T2, hb, he, hT⟩ := h.exists_T
  -- the forces
  obtain ⟨F, hFp, hF⟩ := Casc.exists_force hb (fun n => FF (S n).φ (S n).ψ)
    (fun m n hmn => (h.φ_eqLt hmn).FF (h.ψ_eqLt hmn))
    (fun n p hp => FF_eq_zero_of_local (h.φ_local_zero hp) (h.ψ_local_zero hp))
    (fun w => by
      obtain ⟨N, u, hu, hN⟩ := h.forces_summable he w
      exact ⟨N, u, hu, fun n hn p hp => (hN n hn p hp).1⟩)
  obtain ⟨G, hGp, hG⟩ := Casc.exists_force hb (fun n => GG (S n).φ (S n).ψ)
    (fun m n hmn => (h.φ_eqLt hmn).GG (h.ψ_eqLt hmn))
    (fun n p hp => GG_eq_zero_of_local (h.φ_local_zero hp) (h.ψ_local_zero hp))
    (fun w => by
      obtain ⟨N, u, hu, hN⟩ := h.forces_summable he w
      exact ⟨N, u, hu, fun n hn p hp => (hN n hn p hp).2⟩)
  obtain ⟨ϕ, hϕp, hϕ⟩ := exists_poisson F hFp
  set φ : ℕ → SF3 ℝ := fun n => perx (S n).φ with hφ
  set ψ : ℕ → SF3 ℝ := fun n => perx (S n).ψ with hψ
  have hstabφ : ∀ m n, EqLt (min (S m).b (S n).b) (φ m) (φ n) := by
    intro m n
    refine Casc.perEqLt (h.suppX_φ m) (h.suppX_φ n) ?_
    rcases le_total m n with hmn | hmn
    · exact fun p hp => (h.φ_eqLt hmn p (hp.trans_le (min_le_left _ _))).symm
    · exact fun p hp => h.φ_eqLt hmn p (hp.trans_le (min_le_right _ _))
  have hstabψ : ∀ m n, EqLt (min (S m).b (S n).b) (ψ m) (ψ n) := by
    intro m n
    refine Casc.perEqLt (h.suppX_ψ m) (h.suppX_ψ n) ?_
    rcases le_total m n with hmn | hmn
    · exact fun p hp => (h.ψ_eqLt hmn p (hp.trans_le (min_le_left _ _))).symm
    · exact fun p hp => h.ψ_eqLt hmn p (hp.trans_le (min_le_right _ _))
  have hF' : ∀ n, EqLt (S n).b F (FF (φ n) (ψ n)) := fun n => by
    rw [hφ, hψ]; simp only [perx_FF (h.suppX_φ n) (h.suppX_ψ n)]; exact hF n
  have hG' : ∀ n, EqLt (S n).b G (GG (φ n) (ψ n)) := fun n => by
    rw [hφ, hψ]; simp only [perx_GG (h.suppX_φ n) (h.suppX_ψ n)]; exact hG n
  obtain ⟨u, B, p, huB, hsol, su, sB, sp⟩ := exists_glued_solution (T := T) (b := fun n => (S n).b)
    (φ := φ) (ψ := ψ) (ϕ := ϕ) (G := G) (fun n => (hb n).le) hT hstabφ hstabψ
    (fun n => isPer_per _) (fun n => isPer_per _) hϕp
    (fun n t h0 ht x y => by
      have h5 : cellInt F t = 0 := by
        rw [← cellInt_FF (isPer_per (S n).φ) (isPer_per (S n).ψ) t]
        simp only [cellInt]
        refine intervalIntegral.integral_congr fun x _ =>
          intervalIntegral.integral_congr fun y _ => hF' n _ (by simpa using ht)
      rw [hϕ t ⟨h0, ht.le.trans ((hb n).le.trans T2)⟩, h5, mul_zero, sub_zero]
      exact hF' n _ (by simpa using ht))
    (fun n t h0 ht x y => ⟨(hG' n).pd 1 _ (by simpa using ht), (hG' n).pd 2 _ (by simpa using ht)⟩)
  refine ⟨T, perp ϕ, perp G, u, B, p, T1, T2, ⟨(contDiff_vec _ _).contDiffOn, fun t _ =>
    periodic2_perp hϕp t⟩, ⟨(contDiff_vec _ _).contDiffOn, fun t _ => periodic2_perp hGp t⟩,
    fun t _ => ⟨divg_perp ϕ t, divg_perp G t⟩, fun t _ => ⟨zeroMean_perp hϕp t, zeroMean_perp hGp t⟩,
    hsol, su, sB, sp, ?_, ?_, ?_, ?_⟩
  · -- the solution vanishes for `t < 1/2`
    intro t ht
    have ht0 : t < (S 0).b := by rw [h.b_zero]; linarith [ht.2]
    obtain ⟨e1, e2⟩ := huB 0 t ht0
    have key : ∀ a : SF3 ℝ, SuppX a → (∀ q : Pt 3, q 0 ≤ 1 / 2 → a q = 0) → perp (perx a) t = 0 := by
      intro a ha hz
      have h5 : EqLt (1 / 2) (perx a) 0 := fun q hq => by
        rw [perx_apply ha, hz _ (by simpa using hq.le)]; rfl
      rw [h5.perp ht.2]; funext x; simp [perp, vec]
    rw [e1, e2]
    exact ⟨key _ (h.suppX_φ 0) fun q hq => h.φ_early hq, key _ (h.suppX_ψ 0) fun q hq => h.ψ_early hq⟩
  · -- blow-up of the vorticity
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro x
    obtain ⟨n, hn⟩ := (h.tendsto_L.eventually_gt_atTop (x : ℝ)).exists
    filter_upwards [Ioo_mem_nhdsLT (hb (n + 1))] with t ht
    obtain ⟨m, hm⟩ := hT t ht.2
    have hm' : t < (S (max m (n + 1))).b := hm.trans_le (h.b_mono.monotone (le_max_left _ _))
    obtain ⟨a, b, ha, hb', hL⟩ := h.vorticity_large (le_max_right m (n + 1))
      ⟨ht.1.le, ht.2.le.trans (he _)⟩
    rw [(huB _ t hm').1]
    refine lt_of_lt_of_le ?_ (le_supNorm_curl (h.suppX_φ _) ha hb' hL)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (h.L_pos n)).2 hn
  · -- blow-up of the current
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro x
    obtain ⟨n, hn⟩ := (h.tendsto_L.eventually_gt_atTop (x : ℝ)).exists
    filter_upwards [Ioo_mem_nhdsLT (hb (n + 1))] with t ht
    obtain ⟨m, hm⟩ := hT t ht.2
    have hm' : t < (S (max m (n + 1))).b := hm.trans_le (h.b_mono.monotone (le_max_left _ _))
    obtain ⟨a, b, ha, hb', hL⟩ := h.current_large (le_max_right m (n + 1))
      ⟨ht.1.le, ht.2.le.trans (he _)⟩ (ht.2.trans_le (he n))
    rw [(huB _ t hm').2]
    refine lt_of_lt_of_le ?_ (le_supNorm_curl (h.suppX_ψ _) ha hb' hL)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (h.L_pos n)).2 hn
  · intro α hα
    obtain ⟨C, hC⟩ := h.exists_holderBound hα
    refine ⟨C, fun t ht => ?_⟩
    obtain ⟨m, hm⟩ := hT t ht.2
    rw [(huB m t hm).1, (huB m t hm).2]
    exact hC m t fun j => ht.2.le.trans (he j)

end MHD
