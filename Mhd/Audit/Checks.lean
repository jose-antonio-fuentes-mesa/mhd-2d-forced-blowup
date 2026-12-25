/-
Sanity checks for the definitions of `Mhd/Defs.lean`.

Nothing in this file is used in the proofs of the main theorems. It documents that the definitions mean
what they should mean:

1. periodic functions are functions on the torus `(ℝ/2πℤ)²`;
2. `SmoothOn ∞ (Icc 0 T) f` is the space `C^∞([0,T] × 𝕋²)` of the paper: a smooth function whose
   derivatives of all orders extend continuously to `t = T`;
3. the signs in the vorticity and in the system (1.1): explicit solutions;
4. `supNorm` is the norm of `L^∞`, and `HolderBound` is the bound of the norm of `C^α`;
5. the singularity is genuine: after `BlowsUpAt T` no `C¹` solution exists on a longer interval of time.
-/
import Mhd.MainTheorem

open Real Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace MHD.Checks

/-! ### 1. Functions on the torus -/

/-- `2π`-periodic functions are the functions on `(ℝ/2πℤ)²`. -/
theorem periodic2_iff {E : Type*} (f : ℝ × ℝ → E) : Periodic2 f ↔
    ∃ F : AddCircle (2 * π) × AddCircle (2 * π) → E, ∀ x y : ℝ, f (x, y) = F (x, y) := by
  constructor
  · intro h
    have h1 : ∀ y, Function.Periodic (fun x => f (x, y)) (2 * π) := fun y x => (h x y).1
    have h2 : ∀ x, Function.Periodic (fun y => f (x, y)) (2 * π) := fun x y => (h x y).2
    have h3 : Function.Periodic (fun x => (h2 x).lift) (2 * π) := fun x => by
      funext q
      induction q using QuotientAddGroup.induction_on with
      | H y => exact (h x y).1
    refine ⟨fun q => h3.lift q.1 q.2, fun x y => ?_⟩
    rfl
  · rintro ⟨F, hF⟩ x y
    rw [hF, hF, hF, AddCircle.coe_add_period, AddCircle.coe_add_period]
    exact ⟨rfl, rfl⟩

/-! ### 2. The class `C^∞([0,T] × 𝕋²)` -/

/-- The definition of the paper: `f` is smooth on `(0,T) × 𝕋²`, and each of its derivatives extends to a
continuous function on `[0,T] × 𝕋²`. -/
theorem smoothOn_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothOn ∞ (Icc 0 T) f) :
    SmoothOn ∞ (Ico 0 T) f ∧ ∀ n : ℕ, ∃ D : ℝ × (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × (ℝ × ℝ)) (ℝ × ℝ),
      ContinuousOn D (Icc 0 T ×ˢ univ) ∧
        ∀ q ∈ Ioo 0 T ×ˢ (univ : Set (ℝ × ℝ)), D q = iteratedFDeriv ℝ n (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) q := by
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨⟨h.1.mono (prod_mono Ico_subset_Icc_self Subset.rfl), fun t ht => h.2 t (Ico_subset_Icc_self ht)⟩, fun n => ?_⟩
  refine ⟨iteratedFDerivWithin ℝ n (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Icc 0 T ×ˢ univ),
    h.1.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hu, fun q hq => ?_⟩
  have ho : IsOpen (Ioo 0 T ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hn : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 q :=
    mem_of_superset (ho.mem_nhds hq) (prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact iteratedFDerivWithin_eq_iteratedFDeriv hu ((h.1.contDiffAt hn).of_le (by exact_mod_cast le_top))
    ⟨Ioo_subset_Icc_self hq.1, hq.2⟩

/-! ### 3. Signs, and explicit solutions -/

/-- The vorticity of the rotation `(-x₂, x₁)` is `2`, and its divergence is zero. -/
example (x : ℝ × ℝ) : curl (fun x => (-x.2, x.1)) x = 2 ∧ divg (fun x => (-x.2, x.1)) x = 0 := by
  constructor
  · simp only [curl, pd₁, pd₂]
    rw [deriv_id'', deriv.fun_neg, deriv_id'']; norm_num
  · simp only [divg, pd₁, pd₂]
    rw [deriv_const, deriv_const]; norm_num

/-- A field that does not depend on time. -/
theorem derivWithin_steady (v : ℝ × ℝ → ℝ × ℝ) (s : Set ℝ) (t : ℝ) (x : ℝ × ℝ) :
    derivWithin (fun _ : ℝ => v x) s t = 0 := by simp

theorem steady_smooth {n : ℕ∞ω} {v : ℝ × ℝ → ℝ × ℝ} (h : ContDiff ℝ n v) (hp : Periodic2 v) (J : Set ℝ) :
    SmoothOn n J (fun _ => v) := ⟨(h.comp contDiff_snd).contDiffOn, fun _ _ => hp⟩

/-- **Alfvénic states.** For every divergence-free field `v` the pair `u = B = v`, with constant pressure, is
a steady solution of (1.1) without forces. This checks the relative signs of the non-linear terms. -/
theorem alfven {v : ℝ × ℝ → ℝ × ℝ} (h : ContDiff ℝ 1 v) (hp : Periodic2 v) (hd : ∀ x, divg v x = 0) (T : ℝ) :
    IsSolution T 0 0 (fun _ => v) (fun _ => v) (fun _ _ => 0) where
  u_C1 := steady_smooth h hp _
  B_C1 := steady_smooth h hp _
  p_C1 _ _ := ⟨contDiff_const, fun _ _ => ⟨rfl, rfl⟩⟩
  div_u _ _ := hd
  div_B _ _ := hd
  momentum t _ x := by
    have e : grad (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0 := by
      simp only [grad, pd₁, pd₂, deriv_const]; rfl
    rw [derivWithin_steady, e, zero_add, add_zero]
    exact (add_zero _).symm
  induction t _ x := by
    rw [derivWithin_steady, zero_add]
    exact (add_zero _).symm

/-- **Forced shear flows.** `u = (a(t) sin x₂, 0)`, `B = (b(t) sin x₂, 0)`, `p = c(t) sin x₁`: the forces are
`f = (a' sin x₂ + c cos x₁, 0)` and `g = (b' sin x₂, 0)`. This checks the signs of the linear terms. -/
theorem shear {a b c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (T : ℝ) :
    IsSolution T (fun t x => (deriv a t * sin x.2 + c t * cos x.1, 0)) (fun t x => (deriv b t * sin x.2, 0))
      (fun t x => (a t * sin x.2, 0)) (fun t x => (b t * sin x.2, 0)) (fun t x => c t * sin x.1) := by
  have s1 : ∀ {a : ℝ → ℝ}, ContDiff ℝ 1 a → SmoothOn 1 (Ico 0 T) (fun t (x : ℝ × ℝ) => ((a t * sin x.2, 0) : ℝ × ℝ)) :=
    fun ha => ⟨((ha.comp contDiff_fst).mul (contDiff_sin.comp (contDiff_snd.comp contDiff_snd))).prodMk contDiff_const
      |>.contDiffOn, fun t _ x y => by simp [sin_add_two_pi]⟩
  have p1 : ∀ (r : ℝ) (x : ℝ × ℝ), pd₁ (fun y : ℝ × ℝ => r * sin y.2) x = 0 := fun r x => by
    simp only [pd₁, deriv_const]
  have p2 : ∀ (r : ℝ) (x : ℝ × ℝ), pd₂ (fun y : ℝ × ℝ => r * sin y.2) x = r * cos x.2 := fun r x => by
    simp only [pd₂]; rw [deriv_const_mul_field, Real.deriv_sin]
  have p0 : ∀ x : ℝ × ℝ, pd₁ (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0 ∧ pd₂ (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0 := fun x => by
    simp only [pd₁, pd₂, deriv_const, and_self]
  have hdiv : ∀ (r : ℝ) (x : ℝ × ℝ), divg (fun x : ℝ × ℝ => ((r * sin x.2, 0) : ℝ × ℝ)) x = 0 := fun r x => by
    simp only [divg]; rw [p1, (p0 x).2, add_zero]
  have hadv : ∀ (r s : ℝ) (x : ℝ × ℝ), adv (fun x : ℝ × ℝ => ((r * sin x.2, 0) : ℝ × ℝ))
      (fun x : ℝ × ℝ => ((s * sin x.2, 0) : ℝ × ℝ)) x = 0 := fun r s x => by
    simp only [adv]; rw [p1, (p0 x).1, (p0 x).2]; simp
  have ht : ∀ {a : ℝ → ℝ}, ContDiff ℝ 1 a → ∀ t ∈ Ico 0 T, ∀ x : ℝ × ℝ,
      derivWithin (fun s => ((a s * sin x.2, 0) : ℝ × ℝ)) (Ico 0 T) t = (deriv a t * sin x.2, 0) := fun {a} ha t ht x => by
    have h1 : HasDerivAt (fun s => ((a s * sin x.2, 0) : ℝ × ℝ)) (deriv a t * sin x.2, 0) t :=
      (((ha.differentiable one_ne_zero) t).hasDerivAt.mul_const _).prodMk (hasDerivAt_const t (0 : ℝ))
    exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have hgr : ∀ (r : ℝ) (x : ℝ × ℝ), grad (fun x : ℝ × ℝ => r * sin x.1) x = (r * cos x.1, 0) := fun r x => by
    simp only [grad, pd₁, pd₂, deriv_const]; rw [deriv_const_mul_field, Real.deriv_sin]
  refine ⟨s1 ha, s1 hb, fun t _ => ⟨contDiff_const.mul (contDiff_sin.comp contDiff_fst), fun x y => by simp [sin_add_two_pi]⟩,
    fun t _ x => hdiv _ x, fun t _ x => hdiv _ x, fun t h x => ?_, fun t h x => ?_⟩
  · rw [ht ha t h x, hadv, hadv, hgr]; simp
  · rw [ht hb t h x, hadv, hadv]; simp

/-! ### 4. The norms -/

/-- For continuous functions `supNorm` is the norm of `L^∞`. -/
theorem supNorm_eq_eLpNorm {a : ℝ × ℝ → ℝ} (ha : Continuous a) : supNorm a = eLpNorm a ⊤ volume := by
  have e : supNorm a = ⨆ x, ‖a x‖ₑ := by
    refine iSup_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs]
  rw [eLpNorm_exponent_top ha.aestronglyMeasurable, e]
  refine le_antisymm (iSup_le fun x => ?_) (essSup_le_of_ae_le _ (Eventually.of_forall fun x => le_iSup (fun x => ‖a x‖ₑ) x))
  by_contra hx
  rw [not_le] at hx
  have ho : IsOpen {y | eLpNormEssSup a volume < ‖a y‖ₑ} := isOpen_lt continuous_const ha.eNorm
  have h0 : volume {y | eLpNormEssSup a volume < ‖a y‖ₑ} = 0 := by
    have h1 := ae_iff.1 (eNorm_ae_le_eLpNormEssSup a (volume : Measure (ℝ × ℝ)))
    simpa only [not_le] using h1
  exact (ho.measure_pos volume ⟨x, hx⟩).ne' h0

/-- `HolderBound α C v` says that `|v| ≤ C`, and that `v` is Hölder continuous of exponent `α` with
constant `C`. -/
theorem holderBound_iff {α C : NNReal} {v : ℝ × ℝ → ℝ × ℝ} :
    HolderBound α C v ↔ (∀ x, ‖v x‖ ≤ C) ∧ HolderWith C α v := by
  refine and_congr_right fun _ => ⟨fun h x y => ?_, fun h x y => ?_⟩
  · have h1 := h x y
    rw [← dist_eq_norm, ← dist_eq_norm] at h1
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [← dist_eq_norm, ← dist_eq_norm]; exact h.dist_le x y

/-! ### 5. The singularity is genuine -/

/-- If the solution develops a singularity at time `T`, then there is no `C¹` solution with the same data on
an interval `[0, T')` with `T' > T`, whatever the forces are after the time `T`. -/
theorem no_continuation {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ × ℝ → ℝ × ℝ} {u₀ B₀ : ℝ × ℝ → ℝ × ℝ}
    (h : BlowsUpAt T f g u₀ B₀) {T' : ℝ} (hT' : T < T') {f' g' : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Ico 0 T, f' t = f t) (hg : ∀ t ∈ Ico 0 T, g' t = g t) :
    ¬ ∃ (u B : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ → ℝ × ℝ → ℝ), IsSolution T' f' g' u B p ∧ u 0 = u₀ ∧ B 0 = B₀ := by
  rintro ⟨u', B', p', hs, h1, h2⟩
  obtain ⟨u, B, p, -, -, -, -, -, -, huniq, hω, -, -⟩ := h
  have hs' := hs.mono hT'.le
  have hs2 : IsSolution T f g u' B' p' :=
    ⟨hs'.u_C1, hs'.B_C1, hs'.p_C1, hs'.div_u, hs'.div_B, fun t ht x => by rw [← hf t ht]; exact hs'.momentum t ht x,
      fun t ht x => by rw [← hg t ht]; exact hs'.induction t ht x⟩
  have he := huniq T le_rfl u' B' p' hs2 h1 h2
  obtain ⟨M, hM⟩ := exists_bound_pd hT' hs.u_C1
  -- the vorticity is bounded up to the time `T`
  have hb : ∀ t ∈ Ico 0 T, supNorm (curl (u t)) ≤ ENNReal.ofReal (M + M) := fun t ht => by
    rw [← (he t ht).1]
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨-, h3, h4, -⟩ := hM t ⟨ht.1, ht.2.le⟩ x
    exact (abs_sub _ _).trans (add_le_add h4 h3)
  have h4 : ∀ᶠ t in 𝓝[<] T, ENNReal.ofReal (M + M) < supNorm (curl (u t)) :=
    hω.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)
  obtain ⟨t, h5, h6⟩ := (h4.and (Ico_mem_nhdsLT hT)).exists
  exact absurd (hb t h6) (not_le.2 h5)

end MHD.Checks
