/-
The formulation of Theorems 1.1 and 1.2 in `Mhd/Audit/LiteralDefs.lean`, on the quotient `𝕋² = (ℝ/2πℤ)²`,
follows from `mhd_blowup` and `mhd_blowup_data`. Nothing in this file is used in the proofs of the main theorems.
-/
import Mhd.Audit.LiteralDefs
import Mhd.Audit.Checks

open Real Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

noncomputable section

namespace MHD.Literal

/-! ### Functions on the torus and periodic functions -/

theorem isOpenQuotientMap_pr : IsOpenQuotientMap pr :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk

theorem pr_surjective : Function.Surjective pr := isOpenQuotientMap_pr.surjective

theorem pr_add (x y : ℝ × ℝ) : pr (x + y) = pr x + pr y := rfl

variable {E : Type*}

theorem periodic2_pr (v : T2 → E) : Periodic2 (fun x => v (pr x)) := (Checks.periodic2_iff _).2 ⟨v, fun _ _ => rfl⟩

/-- The function on the torus defined by a periodic function. -/
def desc (a : ℝ × ℝ → E) (z : T2) : E := a (Function.surjInv pr_surjective z)

theorem desc_pr {a : ℝ × ℝ → E} (h : Periodic2 a) (x : ℝ × ℝ) : desc a (pr x) = a x := by
  obtain ⟨F, hF⟩ := (Checks.periodic2_iff a).1 h
  have h1 : ∀ y : ℝ × ℝ, a y = F (pr y) := fun y => hF y.1 y.2
  rw [desc, h1, h1, Function.surjInv_eq pr_surjective (pr x)]

/-! ### Derivatives -/

section Derivatives

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem d₁_pr (v : T2 → E) (x : ℝ × ℝ) : d₁ v (pr x) = deriv (fun s => v (pr (s, x.2))) x.1 := by
  have e : (fun s : ℝ => v (pr x + pr (s, 0))) = fun s => (fun r => v (pr (r, x.2))) (x.1 + s) := by
    funext s
    rw [← pr_add]
    change v (pr (x.1 + s, x.2 + 0)) = _
    rw [add_zero]
  rw [d₁, e]
  exact (deriv_comp_const_add (fun r => v (pr (r, x.2))) x.1 0).trans (by rw [add_zero])

theorem d₂_pr (v : T2 → E) (x : ℝ × ℝ) : d₂ v (pr x) = deriv (fun s => v (pr (x.1, s))) x.2 := by
  have e : (fun s : ℝ => v (pr x + pr (0, s))) = fun s => (fun r => v (pr (x.1, r))) (x.2 + s) := by
    funext s
    rw [← pr_add]
    change v (pr (x.1 + 0, x.2 + s)) = _
    rw [add_zero]
  rw [d₂, e]
  exact (deriv_comp_const_add (fun r => v (pr (x.1, r))) x.2 0).trans (by rw [add_zero])

end Derivatives

section Fields

variable {v : T2 → ℝ × ℝ}

theorem d₁_pair (h : ContDiff ℝ 1 (fun x => v (pr x))) (x : ℝ × ℝ) :
    d₁ v (pr x) = (pd₁ (fun y => (v (pr y)).1) x, pd₁ (fun y => (v (pr y)).2) x) := by
  have h1 : Differentiable ℝ (fun s : ℝ => v (pr (s, x.2))) :=
    (h.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const _))
  have h2 := (h1 x.1).hasDerivAt
  rw [d₁_pr]
  exact Prod.ext (hasDerivAt_fst' h2).deriv.symm (hasDerivAt_snd' h2).deriv.symm

theorem d₂_pair (h : ContDiff ℝ 1 (fun x => v (pr x))) (x : ℝ × ℝ) :
    d₂ v (pr x) = (pd₂ (fun y => (v (pr y)).1) x, pd₂ (fun y => (v (pr y)).2) x) := by
  have h1 : Differentiable ℝ (fun s : ℝ => v (pr (x.1, s))) :=
    (h.differentiable one_ne_zero).comp ((differentiable_const _).prodMk differentiable_id)
  have h2 := (h1 x.2).hasDerivAt
  rw [d₂_pr]
  exact Prod.ext (hasDerivAt_fst' h2).deriv.symm (hasDerivAt_snd' h2).deriv.symm

theorem conv_pr (a : T2 → ℝ × ℝ) (h : ContDiff ℝ 1 (fun x => v (pr x))) (x : ℝ × ℝ) :
    conv a v (pr x) = adv (fun y => a (pr y)) (fun y => v (pr y)) x := by
  rw [conv, d₁_pair h, d₂_pair h]; rfl

theorem dv_pr (h : ContDiff ℝ 1 (fun x => v (pr x))) (x : ℝ × ℝ) :
    dv v (pr x) = divg (fun y => v (pr y)) x := by
  rw [dv, d₁_pair h, d₂_pair h]; rfl

theorem rot_pr (h : ContDiff ℝ 1 (fun x => v (pr x))) (x : ℝ × ℝ) :
    rot v (pr x) = curl (fun y => v (pr y)) x := by
  rw [rot, d₁_pair h, d₂_pair h]; rfl

theorem nabla_pr (p : T2 → ℝ) (x : ℝ × ℝ) : nabla p (pr x) = grad (fun y => p (pr y)) x := by
  rw [nabla, d₁_pr, d₂_pr]; rfl

end Fields

/-- The derivative in time only depends on the values on `[0, T')`. -/
theorem dt_pr {F : ℝ → T2 → ℝ × ℝ} {G : ℝ → ℝ × ℝ → ℝ × ℝ} {T' : ℝ} (h : ∀ s ∈ Ico 0 T', ∀ x, F s (pr x) = G s x)
    {t : ℝ} (ht : t ∈ Ico 0 T') (x : ℝ × ℝ) : dt F t (pr x) = derivWithin (fun s => G s x) (Ico 0 T') t := by
  have e : Ici (0 : ℝ) =ᶠ[𝓝 t] Ico 0 T' := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    exact ⟨fun h0 => ⟨h0, hs⟩, fun h0 => h0.1⟩
  rw [dt, derivWithin_congr_set e]
  exact derivWithin_congr (fun s hs => h s hs x) (h t ht x)

/-! ### Solutions -/

/-- A solution on the torus is a periodic solution. -/
theorem IsC1Solution.toIsSolution {T' : ℝ} {f g u B : ℝ → T2 → ℝ × ℝ} (h : IsC1Solution T' f g u B) :
    ∃ p, IsSolution T' (fun t x => f t (pr x)) (fun t x => g t (pr x)) (fun t x => u t (pr x))
      (fun t x => B t (pr x)) p := by
  obtain ⟨hu, hB, p, hp⟩ := h
  have su : SmoothOn 1 (Ico 0 T') (fun t x => u t (pr x)) := ⟨hu, fun t _ => periodic2_pr _⟩
  have sB : SmoothOn 1 (Ico 0 T') (fun t x => B t (pr x)) := ⟨hB, fun t _ => periodic2_pr _⟩
  refine ⟨fun t x => p t (pr x), su, sB, fun t ht => ⟨(hp t ht).1, periodic2_pr _⟩, fun t ht x => ?_, fun t ht x => ?_,
    fun t ht x => ?_, fun t ht x => ?_⟩
  · rw [← dv_pr (su.contDiff_slice ht)]; exact ((hp t ht).2 _).2.2.1
  · rw [← dv_pr (sB.contDiff_slice ht)]; exact ((hp t ht).2 _).2.2.2
  · have h1 := ((hp t ht).2 (pr x)).1
    rwa [dt_pr (G := fun t x => u t (pr x)) (fun _ _ _ => rfl) ht, conv_pr _ (su.contDiff_slice ht), nabla_pr,
      conv_pr _ (sB.contDiff_slice ht)] at h1
  · have h1 := ((hp t ht).2 (pr x)).2.1
    rwa [dt_pr (G := fun t x => B t (pr x)) (fun _ _ _ => rfl) ht, conv_pr _ (sB.contDiff_slice ht),
      conv_pr _ (su.contDiff_slice ht)] at h1

/-- Only the values of the forces for `t ∈ [0, T')` matter. -/
theorem _root_.MHD.IsSolution.congr_forces {T' : ℝ} {f g f' g' u B : ℝ → ℝ × ℝ → ℝ × ℝ} {p : ℝ → ℝ × ℝ → ℝ}
    (h : IsSolution T' f g u B p) (hf : ∀ t ∈ Ico 0 T', f' t = f t) (hg : ∀ t ∈ Ico 0 T', g' t = g t) :
    IsSolution T' f' g' u B p :=
  ⟨h.u_C1, h.B_C1, h.p_C1, h.div_u, h.div_B, fun t ht x => by rw [hf t ht]; exact h.momentum t ht x,
    fun t ht x => by rw [hg t ht]; exact h.induction t ht x⟩

section Descend

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cnOn_desc {n : ℕ∞ω} {J : Set ℝ} {F : ℝ → ℝ × ℝ → E} (h : SmoothOn n J F) : CnOn n J (fun t => desc (F t)) :=
  h.1.congr fun q hq => desc_pr (h.2 q.1 hq.1) q.2

/-- A periodic solution is a solution on the torus. -/
theorem isC1Solution_desc {T : ℝ} {f g u B : ℝ → ℝ × ℝ → ℝ × ℝ} {p : ℝ → ℝ × ℝ → ℝ} (h : IsSolution T f g u B p)
    (hf : ∀ t ∈ Ico 0 T, Periodic2 (f t)) (hg : ∀ t ∈ Ico 0 T, Periodic2 (g t)) :
    IsC1Solution T (fun t => desc (f t)) (fun t => desc (g t)) (fun t => desc (u t)) (fun t => desc (B t)) := by
  have eu : ∀ t ∈ Ico 0 T, (fun x => desc (u t) (pr x)) = u t := fun t ht => funext (desc_pr (h.u_C1.2 t ht))
  have eB : ∀ t ∈ Ico 0 T, (fun x => desc (B t) (pr x)) = B t := fun t ht => funext (desc_pr (h.B_C1.2 t ht))
  have ep : ∀ t ∈ Ico 0 T, (fun x => desc (p t) (pr x)) = p t := fun t ht => funext (desc_pr (h.p_C1 t ht).2)
  refine ⟨cnOn_desc h.u_C1, cnOn_desc h.B_C1, fun t => desc (p t), fun t ht => ⟨?_, fun z => ?_⟩⟩
  · rw [ep t ht]; exact (h.p_C1 t ht).1
  obtain ⟨x, rfl⟩ := pr_surjective z
  have cu : ContDiff ℝ 1 (fun x => desc (u t) (pr x)) := by rw [eu t ht]; exact h.u_C1.contDiff_slice ht
  have cB : ContDiff ℝ 1 (fun x => desc (B t) (pr x)) := by rw [eB t ht]; exact h.B_C1.contDiff_slice ht
  rw [dt_pr (G := u) (fun s hs => desc_pr (h.u_C1.2 s hs)) ht, dt_pr (G := B) (fun s hs => desc_pr (h.B_C1.2 s hs)) ht,
    conv_pr _ cu, conv_pr _ cB, conv_pr _ cB, conv_pr _ cu, nabla_pr, dv_pr cu, dv_pr cB, eu t ht, eB t ht, ep t ht]
  have ef : (fun t => desc (f t)) t (pr x) = f t x := desc_pr (hf t ht) x
  have eg : (fun t => desc (g t)) t (pr x) = g t x := desc_pr (hg t ht) x
  rw [ef, eg]
  exact ⟨h.momentum t ht x, h.induction t ht x, h.div_u t ht x, h.div_B t ht x⟩

/-- The space `C^∞([0,T] × 𝕋²)`. -/
theorem smoothUpTo_desc {T : ℝ} {F : ℝ → ℝ × ℝ → E} (hT : 0 < T) (h : SmoothOn ∞ (Icc 0 T) F) :
    SmoothUpTo T (fun t => desc (F t)) := by
  have e : EqOn (fun q : ℝ × (ℝ × ℝ) => desc (F q.1) (pr q.2)) (fun q => F q.1 q.2) (Icc 0 T ×ˢ univ) :=
    fun q hq => desc_pr (h.2 q.1 hq.1) q.2
  have hs : Ico 0 T ×ˢ (univ : Set (ℝ × ℝ)) ⊆ Icc 0 T ×ˢ univ := prod_mono Ico_subset_Icc_self Subset.rfl
  have hu : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨(h.1.mono hs).congr (e.mono hs), h.1.continuousOn.congr e, fun n => ⟨iteratedFDerivWithin ℝ n
    (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (Icc 0 T ×ˢ univ), h.1.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hu, fun q hq => ?_⟩⟩
  have es : (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ))) =ᶠ[𝓝 q] Ico 0 T ×ˢ univ := by
    have ho : IsOpen {r : ℝ × (ℝ × ℝ) | r.1 < T} := isOpen_lt continuous_fst continuous_const
    filter_upwards [ho.mem_nhds hq.1.2] with r hr
    exact ⟨fun h0 => ⟨⟨h0.1.1, hr⟩, h0.2⟩, fun h0 => hs h0⟩
  rw [iteratedFDerivWithin_congr_set es, iteratedFDerivWithin_congr (e.mono hs) hq]

end Descend

/-! ### Means and norms on the torus -/

theorem continuous_desc [TopologicalSpace E] {a : ℝ × ℝ → E} (h : Periodic2 a) (hc : Continuous a) :
    Continuous (desc a) :=
  isOpenQuotientMap_pr.continuous_comp_iff.1 (by
    have e : desc a ∘ pr = a := funext (desc_pr h)
    rwa [e])

theorem integral_desc {a : ℝ × ℝ → ℝ} (h : Periodic2 a) (hc : Continuous a) :
    ∫ z, desc a z = ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), a (x, y) := by
  have hi : Integrable (desc a) (volume : Measure T2) :=
    (continuous_desc h hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∀ x y : ℝ, a (x, y) = desc a ((x : AddCircle (2 * π)), (y : AddCircle (2 * π))) :=
    fun x y => (desc_pr h (x, y)).symm
  have h1 := AddCircle.intervalIntegral_preimage (2 * π) 0 (fun z₁ : AddCircle (2 * π) => ∫ z₂ : AddCircle (2 * π), desc a (z₁, z₂))
  have h2 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * π), a (x, y) = ∫ z₂ : AddCircle (2 * π), desc a ((x : AddCircle (2 * π)), z₂) := by
    intro x
    have h3 := AddCircle.intervalIntegral_preimage (2 * π) 0 (fun z₂ : AddCircle (2 * π) => desc a ((x : AddCircle (2 * π)), z₂))
    rw [zero_add] at h3
    simp only [e]; exact h3
  rw [zero_add] at h1
  simp only [h2]
  rw [h1]
  exact integral_prod _ hi

theorem integral_desc_zero_iff {v : ℝ × ℝ → ℝ × ℝ} (h : Periodic2 v) (hc : Continuous v) :
    (∫ z, desc v z) = 0 ↔ ZeroMean v := by
  have p1 : Periodic2 (fun x => (v x).1) := fun x y => ⟨congrArg Prod.fst (h x y).1, congrArg Prod.fst (h x y).2⟩
  have p2 : Periodic2 (fun x => (v x).2) := fun x y => ⟨congrArg Prod.snd (h x y).1, congrArg Prod.snd (h x y).2⟩
  have i1 : Integrable (desc fun x => (v x).1) (volume : Measure T2) :=
    (continuous_desc p1 (continuous_fst.comp hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (desc fun x => (v x).2) (volume : Measure T2) :=
    (continuous_desc p2 (continuous_snd.comp hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ z, desc v z) = (∫ z, desc (fun x => (v x).1) z, ∫ z, desc (fun x => (v x).2) z) := integral_pair i1 i2
  rw [e, integral_desc p1 (continuous_fst.comp hc), integral_desc p2 (continuous_snd.comp hc), Prod.mk_eq_zero]
  rfl

/-- The norm of `L^∞` on the torus. -/
theorem eLpNorm_rot {v : ℝ × ℝ → ℝ × ℝ} (h : Periodic2 v) (hc : ContDiff ℝ 1 v) :
    eLpNorm (rot (desc v)) ⊤ volume = supNorm (curl v) := by
  have ev : (fun x => desc v (pr x)) = v := funext (desc_pr h)
  have cv : ContDiff ℝ 1 (fun x => desc v (pr x)) := by rw [ev]; exact hc
  have er : ∀ x, rot (desc v) (pr x) = curl v x := fun x => by rw [rot_pr cv, ev]
  have cc : Continuous (curl v) := by
    have c1 : ∀ {a : ℝ × ℝ → ℝ}, ContDiff ℝ 1 a → Continuous (pd₁ a) ∧ Continuous (pd₂ a) := fun {a} ha => by
      have hd := ha.continuous_fderiv one_ne_zero
      have e1 : pd₁ a = fun x => fderiv ℝ a x (1, 0) := funext fun x => by
        have h1 := ((ha.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt x.1
          ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
        exact h1.deriv
      have e2 : pd₂ a = fun x => fderiv ℝ a x (0, 1) := funext fun x => by
        have h1 := ((ha.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt x.2
          ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
        exact h1.deriv
      rw [e1, e2]
      exact ⟨hd.clm_apply continuous_const, hd.clm_apply continuous_const⟩
    exact (c1 (contDiff_snd.comp hc)).1.sub (c1 (contDiff_fst.comp hc)).2
  have hr : Continuous (rot (desc v)) := isOpenQuotientMap_pr.continuous_comp_iff.1 (by
    have e : rot (desc v) ∘ pr = curl v := funext er
    rwa [e])
  have e : supNorm (curl v) = ⨆ z, ‖rot (desc v) z‖ₑ := by
    rw [← pr_surjective.iSup_comp]
    exact iSup_congr fun x => by rw [er, Real.eNorm_eq_ofReal_abs]
  rw [eLpNorm_exponent_top hr.aestronglyMeasurable, e]
  refine le_antisymm (essSup_le_of_ae_le _ (Eventually.of_forall fun z => le_iSup (fun z => ‖rot (desc v) z‖ₑ) z))
    (iSup_le fun z => ?_)
  by_contra hz
  rw [not_le] at hz
  have ho : IsOpen {w | eLpNormEssSup (rot (desc v)) volume < ‖rot (desc v) w‖ₑ} := isOpen_lt continuous_const hr.eNorm
  have h0 : volume {w | eLpNormEssSup (rot (desc v)) volume < ‖rot (desc v) w‖ₑ} = 0 := by
    have h1 := ae_iff.1 (eNorm_ae_le_eLpNormEssSup (rot (desc v)) (volume : Measure T2))
    simpa only [not_le] using h1
  exact (ho.measure_pos volume ⟨z, hz⟩).ne' h0

/-- Two points of the torus have representatives at the same distance. -/
theorem exists_rep (z w : T2) : ∃ x y : ℝ × ℝ, pr x = z ∧ pr y = w ∧ dist x y = dist z w := by
  have key : ∀ a b : AddCircle (2 * π), ∃ x y : ℝ, (x : AddCircle (2 * π)) = a ∧ (y : AddCircle (2 * π)) = b ∧
      dist x y = dist a b := by
    intro a b
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (a - (y : AddCircle (2 * π)))
    set r' : ℝ := r - round ((2 * π)⁻¹ * r) * (2 * π) with hr'
    have e1 : ((r' : ℝ) : AddCircle (2 * π)) = a - (y : AddCircle (2 * π)) := by
      rw [hr', ← hr, AddCircle.coe_sub, sub_eq_self, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero]
    refine ⟨y + r', y, ?_, rfl, ?_⟩
    · rw [AddCircle.coe_add, e1, add_sub_cancel]
    · have e2 : dist a (y : AddCircle (2 * π)) = |r'| := by
        rw [dist_eq_norm, ← hr]; exact AddCircle.norm_eq (2 * π)
      change dist (y + r') y = dist a (y : AddCircle (2 * π))
      rw [e2, Real.dist_eq, add_sub_cancel_left]
  obtain ⟨x₁, y₁, a1, b1, c1⟩ := key z.1 w.1
  obtain ⟨x₂, y₂, a2, b2, c2⟩ := key z.2 w.2
  exact ⟨(x₁, x₂), (y₁, y₂), Prod.ext a1 a2, Prod.ext b1 b2, by rw [Prod.dist_eq, Prod.dist_eq, c1, c2]⟩

theorem holderNorm_desc {v : ℝ × ℝ → ℝ × ℝ} (h : Periodic2 v) {α C : ℝ} (hα : 0 < α) (hb : HolderBound α C v) :
    holderNorm α (desc v) ≤ ENNReal.ofReal C + ENNReal.ofReal C := by
  refine add_le_add (iSup_le fun z => ?_) (iSup_le fun z => iSup_le fun w => iSup_le fun hzw => ?_)
  · obtain ⟨x, rfl⟩ := pr_surjective z
    rw [desc_pr h, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb.1 x)
  · obtain ⟨x, y, rfl, rfl, hd⟩ := exists_rep z w
    have h0 : edist (pr x) (pr y) ≠ 0 := fun h0 => hzw (edist_eq_zero.1 h0)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hb.1 x)
    refine ENNReal.div_le_of_le_mul ?_
    rw [desc_pr h, desc_pr h, ← ofReal_norm, edist_dist, ← hd, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hb.2 x y)

/-! ### The theorems -/

/-- The conclusions of the theorems. -/
theorem singular_desc {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ × ℝ → ℝ × ℝ} {u₀ B₀ : ℝ × ℝ → ℝ × ℝ} (hf : ∀ t ∈ Ico 0 T, Periodic2 (f t))
    (hg : ∀ t ∈ Ico 0 T, Periodic2 (g t)) (h0 : Periodic2 u₀) (h0' : Periodic2 B₀) (h : BlowsUpAt T f g u₀ B₀) :
    Singular T (fun t => desc (f t)) (fun t => desc (g t)) (desc u₀) (desc B₀) := by
  obtain ⟨u, B, p, hs, hu0, hB0, su, sB, -, huniq, hω, hj, hα⟩ := h
  have pu := hs.u_C1.2
  have pB := hs.B_C1.2
  refine ⟨fun t => desc (u t), fun t => desc (B t), ⟨isC1Solution_desc hs hf hg, by rw [← hu0], by rw [← hB0]⟩,
    fun T' hT' u' B' hs' hu' hB' t ht => ?_, cnOn_desc su, cnOn_desc sB, ?_, ?_, fun α ha => ?_⟩
  · obtain ⟨p', hp'⟩ := hs'.toIsSolution
    have hI : ∀ t ∈ Ico 0 T', t ∈ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_le hT'⟩
    have hp2 := hp'.congr_forces (f' := f) (g' := g) (fun t ht => (funext (desc_pr (hf t (hI t ht)))).symm)
      fun t ht => (funext (desc_pr (hg t (hI t ht)))).symm
    obtain ⟨e1, e2⟩ := huniq T' hT' _ _ p' hp2 (by rw [hu']; exact funext (desc_pr h0))
      (by rw [hB']; exact funext (desc_pr h0')) t ht
    constructor
    · funext z
      obtain ⟨x, rfl⟩ := pr_surjective z
      exact (congrFun e1 x).trans (desc_pr (pu t (hI t ht)) x).symm
    · funext z
      obtain ⟨x, rfl⟩ := pr_surjective z
      exact (congrFun e2 x).trans (desc_pr (pB t (hI t ht)) x).symm
  · refine hω.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact (eLpNorm_rot (pu t ht) (hs.u_C1.contDiff_slice ht)).symm
  · refine hj.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact (eLpNorm_rot (pB t ht) (hs.B_C1.contDiff_slice ht)).symm
  · obtain ⟨C, hC⟩ := hα α ha
    refine lt_of_le_of_lt (iSup_le fun t => iSup_le fun ht => add_le_add
      (holderNorm_desc (pu t ht) ha.1 (hC t ht).1) (holderNorm_desc (pB t ht) ha.1 (hC t ht).2)) ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
      ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩

/-- Divergence-free fields. -/
theorem dv_desc {v : ℝ × ℝ → ℝ × ℝ} (h : Periodic2 v) (hc : ContDiff ℝ 1 v) (hd : ∀ x, divg v x = 0) (z : T2) :
    dv (desc v) z = 0 := by
  have ev : (fun x => desc v (pr x)) = v := funext (desc_pr h)
  obtain ⟨x, rfl⟩ := pr_surjective z
  rw [dv_pr (by rw [ev]; exact hc), ev]; exact hd x

/-- **Theorem 1.1**, in the formulation of `Mhd/Audit/LiteralDefs.lean`. -/
theorem theorem_1_1 : Theorem_1_1 := by
  obtain ⟨T, f, g, hT, hT2, sf, sg, hdiv, hmean, h⟩ := mhd_blowup
  have cf : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (f t) := fun t ht =>
    SmoothOn.contDiff_slice ⟨sf.1.of_le (by exact_mod_cast le_top), sf.2⟩ ht
  have cg : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (g t) := fun t ht =>
    SmoothOn.contDiff_slice ⟨sg.1.of_le (by exact_mod_cast le_top), sg.2⟩ ht
  have p0 : Periodic2 (0 : ℝ × ℝ → ℝ × ℝ) := fun _ _ => ⟨rfl, rfl⟩
  refine ⟨T, ⟨hT, hT2⟩, fun t => desc (f t), fun t => desc (g t), smoothUpTo_desc hT sf, smoothUpTo_desc hT sg,
    fun t ht => ⟨dv_desc (sf.2 t ht) (cf t ht) (hdiv t ht).1, dv_desc (sg.2 t ht) (cg t ht) (hdiv t ht).2⟩,
    fun t ht => ⟨(integral_desc_zero_iff (sf.2 t ht) (cf t ht).continuous).2 (hmean t ht).1,
      (integral_desc_zero_iff (sg.2 t ht) (cg t ht).continuous).2 (hmean t ht).2⟩, ?_⟩
  exact singular_desc hT (fun t ht => sf.2 t (Ico_subset_Icc_self ht)) (fun t ht => sg.2 t (Ico_subset_Icc_self ht)) p0 p0 h

/-- **Theorem 1.2**, in the formulation of `Mhd/Audit/LiteralDefs.lean`. -/
theorem theorem_1_2 : Theorem_1_2 := by
  intro u₀ B₀ hu hB hud hBd
  have cu : ContDiff ℝ 1 (fun x => u₀ (pr x)) := hu.of_le (by exact_mod_cast le_top)
  have cB : ContDiff ℝ 1 (fun x => B₀ (pr x)) := hB.of_le (by exact_mod_cast le_top)
  have pu := periodic2_pr u₀
  have pB := periodic2_pr B₀
  obtain ⟨T, f, g, hT, hT2, sf, sg, hdiv, m1, m2, h⟩ := mhd_blowup_data (fun x => u₀ (pr x)) (fun x => B₀ (pr x)) hu pu
    (fun x => by rw [← dv_pr cu]; exact hud _) hB pB fun x => by rw [← dv_pr cB]; exact hBd _
  have cf : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (f t) := fun t ht =>
    SmoothOn.contDiff_slice ⟨sf.1.of_le (by exact_mod_cast le_top), sf.2⟩ ht
  have cg : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (g t) := fun t ht =>
    SmoothOn.contDiff_slice ⟨sg.1.of_le (by exact_mod_cast le_top), sg.2⟩ ht
  have eu : desc (fun x => u₀ (pr x)) = u₀ := funext fun z => by
    obtain ⟨x, rfl⟩ := pr_surjective z; exact desc_pr pu x
  have eB : desc (fun x => B₀ (pr x)) = B₀ := funext fun z => by
    obtain ⟨x, rfl⟩ := pr_surjective z; exact desc_pr pB x
  refine ⟨T, ⟨hT, hT2⟩, fun t => desc (f t), fun t => desc (g t), smoothUpTo_desc hT sf, smoothUpTo_desc hT sg,
    fun t ht => ⟨dv_desc (sf.2 t ht) (cf t ht) (hdiv t ht).1, dv_desc (sg.2 t ht) (cg t ht) (hdiv t ht).2⟩, ?_,
    fun h0 t ht => ?_, fun h0 t ht => ?_⟩
  · have h1 := singular_desc hT (fun t ht => sf.2 t (Ico_subset_Icc_self ht)) (fun t ht => sg.2 t (Ico_subset_Icc_self ht))
      pu pB h
    rwa [eu, eB] at h1
  · refine (integral_desc_zero_iff (sf.2 t ht) (cf t ht).continuous).2 (m1 ?_ t ht)
    rw [← integral_desc_zero_iff pu cu.continuous, eu]; exact h0
  · refine (integral_desc_zero_iff (sg.2 t ht) (cg t ht).continuous).2 (m2 ?_ t ht)
    rw [← integral_desc_zero_iff pB cB.continuous, eB]; exact h0

end MHD.Literal
