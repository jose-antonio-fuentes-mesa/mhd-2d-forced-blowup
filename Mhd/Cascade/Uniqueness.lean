/-
Uniqueness of `C¹` solutions of the MHD system (end of Section 2.4 of the paper): energy estimate for
the difference of two solutions with the same data and forces, and Gronwall's lemma.
-/
import Mhd.Cascade.CellIntegral

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

/-! ### The energy as a function of time -/

theorem hasDerivAt_cellI {w : ℝ → ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hw : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => cellI (w s)) (cellI (fun x => deriv (fun s => w s x) t)) t := by
  -- the inner integral
  have h1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ => w q.1.1 (q.1.2, q.2)) ((J ×ˢ univ) ×ˢ univ) :=
    hw.comp ((contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn)
      fun q hq => ⟨hq.1.1, mem_univ _⟩
  have hJ2 : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
  set I : ℝ × ℝ → ℝ := fun q => ∫ y in (0 : ℝ)..(2 * π), w q.1 (q.2, y) with hI
  have h2 : ContDiffOn ℝ 1 I (J ×ˢ univ) :=
    ContDiffOn.parametric_intervalIntegral (f := fun (q : ℝ × ℝ) (y : ℝ) => w q.1 (q.2, y)) hJ2
      (n := 1) (h1.mono (prod_mono subset_rfl (subset_univ _)))
  have h3 : HasDerivAt (fun s => ∫ x in (0 : ℝ)..(2 * π), I (s, x))
      (∫ x in (0 : ℝ)..(2 * π), deriv (fun s => I (s, x)) t) t := by
    have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun s x => I (s, x)) (x₀ := t) (hJ.mem_nhds ht) (a := 0) (b := 2 * π)
      (h2.mono (prod_mono subset_rfl (subset_univ _)))).hasDerivAt
    refine h.congr_deriv ?_
    rw [ContinuousLinearMap.intervalIntegral_apply]
    · simp only [fderiv_apply_one_eq_deriv]
    · have hc : Continuous fun x : ℝ => fderiv ℝ (fun s => I (s, x)) t := by
        have e : (fun x : ℝ => fderiv ℝ (fun s => I (s, x)) t) = fun x =>
            (fderiv ℝ I (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
          funext x
          have hd : DifferentiableAt ℝ I (t, x) :=
            (h2.differentiableOn one_ne_zero).differentiableAt (hJ2.mem_nhds ⟨ht, mem_univ _⟩)
          exact (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).fderiv
        rw [e]
        have hcf : Continuous fun x : ℝ => fderiv ℝ I (t, x) :=
          (h2.continuousOn_fderiv_of_isOpen hJ2 le_rfl).comp_continuous (by fun_prop)
            fun x => ⟨ht, mem_univ _⟩
        exact hcf.clm_comp continuous_const
      exact hc.intervalIntegrable _ _
  refine h3.congr_deriv ?_
  rw [cellI]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h4 : ContDiffOn ℝ 1 (Function.uncurry fun (s : ℝ) (y : ℝ) => w s (x, y))
      (J ×ˢ uIcc 0 (2 * π)) :=
    hw.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn)
      fun q hq => ⟨hq.1, mem_univ _⟩
  have h5 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s y => w s (x, y)) (x₀ := t) (hJ.mem_nhds ht) h4).hasDerivAt
  change deriv (fun s => ∫ y in (0 : ℝ)..(2 * π), w s (x, y)) t = _
  rw [h5.deriv, ContinuousLinearMap.intervalIntegral_apply]
  · simp only [fderiv_apply_one_eq_deriv]
  · have hJ3 : IsOpen (J ×ˢ (univ : Set (ℝ × ℝ))) := hJ.prod isOpen_univ
    have hc : Continuous fun y : ℝ => fderiv ℝ (fun s => w s (x, y)) t := by
      have e : (fun y : ℝ => fderiv ℝ (fun s => w s (x, y)) t) = fun y =>
          (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (t, (x, y))).comp
            (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) := by
        funext y
        have hd : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (t, (x, y)) :=
          (hw.differentiableOn one_ne_zero).differentiableAt (hJ3.mem_nhds ⟨ht, mem_univ _⟩)
        exact (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t (x, y))).fderiv
      rw [e]
      have hcf : Continuous fun y : ℝ =>
          fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (t, (x, y)) :=
        (hw.continuousOn_fderiv_of_isOpen hJ3 le_rfl).comp_continuous (by fun_prop)
          fun x => ⟨ht, mem_univ _⟩
      exact hcf.clm_comp continuous_const
    exact hc.intervalIntegrable _ _

theorem continuousOn_cellI {w : ℝ → ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun s => cellI (w s)) (Icc a b) := by
  set c : ℝ → ℝ := fun t => max a (min b t) with hc
  have hcc : Continuous c := by fun_prop
  have hcm : ∀ t, c t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hce : ∀ t ∈ Icc a b, c t = t := fun t ht => by
    simp only [hc, min_eq_right ht.2, max_eq_right ht.1]
  have h1 : Continuous fun q : ℝ × (ℝ × ℝ) => w (c q.1) q.2 :=
    hw.comp_continuous (f := fun q : ℝ × (ℝ × ℝ) => (c q.1, q.2)) (by fun_prop)
      fun q => ⟨hcm _, mem_univ _⟩
  have h2 : Continuous fun s => cellI (w (c s)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => ∫ y in (0 : ℝ)..(2 * π), w (c s) (x, y)) ?_ _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) y => w (c q.1) (q.2, y)) ?_ _ _
    exact h1.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) (by fun_prop)
  refine h2.continuousOn.congr fun t ht => ?_
  simp only [hce t ht]

/-- Gronwall's lemma in the form in which it is used. -/
theorem eq_zero_of_deriv_le {E E' : ℝ → ℝ} {τ K : ℝ} (hc : ContinuousOn E (Icc 0 τ))
    (hd : ∀ t ∈ Ioo 0 τ, HasDerivAt E (E' t) t) (hb : ∀ t ∈ Ioo 0 τ, E' t ≤ K * E t)
    (h0 : E 0 = 0) (hn : ∀ t, 0 ≤ E t) : ∀ t ∈ Icc 0 τ, E t = 0 := by
  intro t ht
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  have hda : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun s => Real.exp (-K * s) * E s)
      (Real.exp (-K * s) * (-K) * E s + Real.exp (-K * s) * E' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * s) * (-K)) s := by
      have := ((hasDerivAt_id' s).const_mul (-K)).exp
      simpa using this
    exact h1.mul (hd s hs)
  have hanti : AntitoneOn (fun s => Real.exp (-K * s) * E s) (Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) ?_ ?_ ?_
    · exact (Continuous.continuousOn (by fun_prop)).mul hc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hda s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hda s hs).deriv]
      have := hb s hs
      have he := Real.exp_pos (-K * s)
      nlinarith
  have h1 := hanti ⟨le_rfl, hτ⟩ ht ht.1
  simp only [h0, mul_zero] at h1
  have he := Real.exp_pos (-K * t)
  have h2 := hn t
  nlinarith

/-! ### The energy identity at a fixed time -/

/-- The components of a solution at a fixed time are `C¹` functions of `x`. -/
theorem SmoothOn.contDiff_slice {J : Set ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ × ℝ → E} (h : SmoothOn 1 J u) {t : ℝ} (ht : t ∈ J) : ContDiff ℝ 1 (u t) := by
  have := h.1.comp (f := fun x : ℝ × ℝ => (t, x)) (s := univ)
    (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨ht, mem_univ _⟩
  exact contDiffOn_univ.1 this

theorem tri_le {x y z M : ℝ} (h : |z| ≤ M) : x * y * z ≤ M * (x ^ 2 + y ^ 2) / 2 := by
  have h1 := abs_le.1 h
  have hM : 0 ≤ M := (abs_nonneg z).trans h
  have h2 : x * y * z ≤ |x * y| * M := by
    calc x * y * z ≤ |x * y * z| := le_abs_self _
      _ = |x * y| * |z| := abs_mul _ _
      _ ≤ |x * y| * M := by gcongr
  have h3 : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
  nlinarith

/-- The square of the difference of two solutions. -/
def diffSq (u B u' B' : ℝ → ℝ × ℝ → ℝ × ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((u t x).1 - (u' t x).1) ^ 2 + ((u t x).2 - (u' t x).2) ^ 2 +
    ((B t x).1 - (B' t x).1) ^ 2 + ((B t x).2 - (B' t x).2) ^ 2

theorem energy_inequality {U B U' B' a b a' b' f g : ℝ × ℝ → ℝ × ℝ} {p p' : ℝ × ℝ → ℝ} {M : ℝ}
    (hU : ContDiff ℝ 1 U) (hB : ContDiff ℝ 1 B) (hU' : ContDiff ℝ 1 U') (hB' : ContDiff ℝ 1 B')
    (hp : ContDiff ℝ 1 p) (hp' : ContDiff ℝ 1 p')
    (Up : Periodic2 U) (Bp : Periodic2 B) (U'p : Periodic2 U') (B'p : Periodic2 B')
    (pp : Periodic2 p) (p'p : Periodic2 p')
    (dU : ∀ x, divg U x = 0) (dB : ∀ x, divg B x = 0) (dU' : ∀ x, divg U' x = 0)
    (dB' : ∀ x, divg B' x = 0)
    (e1 : ∀ x, a x + adv U U x + grad p x = adv B B x + f x)
    (e2 : ∀ x, b x + adv U B x = adv B U x + g x)
    (e1' : ∀ x, a' x + adv U' U' x + grad p' x = adv B' B' x + f x)
    (e2' : ∀ x, b' x + adv U' B' x = adv B' U' x + g x)
    (hM : ∀ x, |pd₁ (fun y => (U' y).1) x| ≤ M ∧ |pd₂ (fun y => (U' y).1) x| ≤ M ∧
      |pd₁ (fun y => (U' y).2) x| ≤ M ∧ |pd₂ (fun y => (U' y).2) x| ≤ M ∧
      |pd₁ (fun y => (B' y).1) x| ≤ M ∧ |pd₂ (fun y => (B' y).1) x| ≤ M ∧
      |pd₁ (fun y => (B' y).2) x| ≤ M ∧ |pd₂ (fun y => (B' y).2) x| ≤ M)
    (hS : Continuous fun x => 2 * (((U x).1 - (U' x).1) * ((a x).1 - (a' x).1) +
      ((U x).2 - (U' x).2) * ((a x).2 - (a' x).2) + ((B x).1 - (B' x).1) * ((b x).1 - (b' x).1) +
      ((B x).2 - (B' x).2) * ((b x).2 - (b' x).2))) :
    cellI (fun x => 2 * (((U x).1 - (U' x).1) * ((a x).1 - (a' x).1) +
      ((U x).2 - (U' x).2) * ((a x).2 - (a' x).2) + ((B x).1 - (B' x).1) * ((b x).1 - (b' x).1) +
      ((B x).2 - (B' x).2) * ((b x).2 - (b' x).2))) ≤
    8 * M * cellI (fun x => ((U x).1 - (U' x).1) ^ 2 + ((U x).2 - (U' x).2) ^ 2 +
      ((B x).1 - (B' x).1) ^ 2 + ((B x).2 - (B' x).2) ^ 2) := by
  -- components
  set u1 : ℝ × ℝ → ℝ := fun y => (U y).1 with hu1
  set u2 : ℝ × ℝ → ℝ := fun y => (U y).2 with hu2
  set b1 : ℝ × ℝ → ℝ := fun y => (B y).1 with hb1
  set b2 : ℝ × ℝ → ℝ := fun y => (B y).2 with hb2
  set v1 : ℝ × ℝ → ℝ := fun y => (U' y).1 with hv1
  set v2 : ℝ × ℝ → ℝ := fun y => (U' y).2 with hv2
  set c1 : ℝ × ℝ → ℝ := fun y => (B' y).1 with hc1
  set c2 : ℝ × ℝ → ℝ := fun y => (B' y).2 with hc2
  have cu1 : ContDiff ℝ 1 u1 := hU.fst
  have cu2 : ContDiff ℝ 1 u2 := hU.snd
  have cb1 : ContDiff ℝ 1 b1 := hB.fst
  have cb2 : ContDiff ℝ 1 b2 := hB.snd
  have cv1 : ContDiff ℝ 1 v1 := hU'.fst
  have cv2 : ContDiff ℝ 1 v2 := hU'.snd
  have cc1 : ContDiff ℝ 1 c1 := hB'.fst
  have cc2 : ContDiff ℝ 1 c2 := hB'.snd
  set W : ℝ × ℝ → ℝ := fun x => (u1 x - v1 x) ^ 2 + (u2 x - v2 x) ^ 2 + (b1 x - c1 x) ^ 2 +
    (b2 x - c2 x) ^ 2 with hW
  have cW : ContDiff ℝ 1 W := by fun_prop
  -- the fluxes
  set P1 : ℝ × ℝ → ℝ := fun x => W x * u1 x + 2 * (p x - p' x) * (u1 x - v1 x) -
    2 * ((u1 x - v1 x) * (b1 x - c1 x) + (u2 x - v2 x) * (b2 x - c2 x)) * b1 x with hP1
  set P2 : ℝ × ℝ → ℝ := fun x => W x * u2 x + 2 * (p x - p' x) * (u2 x - v2 x) -
    2 * ((u1 x - v1 x) * (b1 x - c1 x) + (u2 x - v2 x) * (b2 x - c2 x)) * b2 x with hP2
  have cP1 : ContDiff ℝ 1 P1 := by fun_prop
  have cP2 : ContDiff ℝ 1 P2 := by fun_prop
  have pP1 : Periodic2 P1 := fun x y => by
    simp only [hP1, hW, hu1, hu2, hb1, hb2, hv1, hv2, hc1, hc2, (Up x y).1, (Up x y).2, (Bp x y).1,
      (Bp x y).2, (U'p x y).1, (U'p x y).2, (B'p x y).1, (B'p x y).2, (pp x y).1, (pp x y).2,
      (p'p x y).1, (p'p x y).2, and_self]
  have pP2 : Periodic2 P2 := fun x y => by
    simp only [hP2, hW, hu1, hu2, hb1, hb2, hv1, hv2, hc1, hc2, (Up x y).1, (Up x y).2, (Bp x y).1,
      (Bp x y).2, (U'p x y).1, (U'p x y).2, (B'p x y).1, (B'p x y).2, (pp x y).1, (pp x y).2,
      (p'p x y).1, (p'p x y).2, and_self]
  -- the pointwise inequality
  have key : ∀ x, 2 * (((U x).1 - (U' x).1) * ((a x).1 - (a' x).1) +
      ((U x).2 - (U' x).2) * ((a x).2 - (a' x).2) + ((B x).1 - (B' x).1) * ((b x).1 - (b' x).1) +
      ((B x).2 - (B' x).2) * ((b x).2 - (b' x).2)) ≤ (8 * M * W x + -pd₁ P1 x) + -pd₂ P2 x := by
    intro x
    have d1 : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ 1 F → HasDerivAt (fun s => F (s, x.2)) (pd₁ F x) x.1 :=
      fun hF => hasDerivAt_pd₁ hF x.1 x.2
    have d2 : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ 1 F → HasDerivAt (fun s => F (x.1, s)) (pd₂ F x) x.2 :=
      fun hF => hasDerivAt_pd₂ hF x.1 x.2
    have q1 := (((((((d1 cu1).sub (d1 cv1)).pow 2).add (((d1 cu2).sub (d1 cv2)).pow 2)).add
      (((d1 cb1).sub (d1 cc1)).pow 2)).add (((d1 cb2).sub (d1 cc2)).pow 2)).mul (d1 cu1)).add
      ((((d1 hp).sub (d1 hp')).const_mul 2).mul ((d1 cu1).sub (d1 cv1))) |>.sub
      ((((((d1 cu1).sub (d1 cv1)).mul ((d1 cb1).sub (d1 cc1))).add
        (((d1 cu2).sub (d1 cv2)).mul ((d1 cb2).sub (d1 cc2)))).const_mul 2).mul (d1 cb1))
    have q2 := (((((((d2 cu1).sub (d2 cv1)).pow 2).add (((d2 cu2).sub (d2 cv2)).pow 2)).add
      (((d2 cb1).sub (d2 cc1)).pow 2)).add (((d2 cb2).sub (d2 cc2)).pow 2)).mul (d2 cu2)).add
      ((((d2 hp).sub (d2 hp')).const_mul 2).mul ((d2 cu2).sub (d2 cv2))) |>.sub
      ((((((d2 cu1).sub (d2 cv1)).mul ((d2 cb1).sub (d2 cc1))).add
        (((d2 cu2).sub (d2 cv2)).mul ((d2 cb2).sub (d2 cc2)))).const_mul 2).mul (d2 cb2))
    have r1 : pd₁ P1 x = (2 * (u1 x - v1 x) * (pd₁ u1 x - pd₁ v1 x) +
        2 * (u2 x - v2 x) * (pd₁ u2 x - pd₁ v2 x) + 2 * (b1 x - c1 x) * (pd₁ b1 x - pd₁ c1 x) +
        2 * (b2 x - c2 x) * (pd₁ b2 x - pd₁ c2 x)) * u1 x + W x * pd₁ u1 x +
        2 * (pd₁ p x - pd₁ p' x) * (u1 x - v1 x) + 2 * (p x - p' x) * (pd₁ u1 x - pd₁ v1 x) -
        2 * ((pd₁ u1 x - pd₁ v1 x) * (b1 x - c1 x) + (u1 x - v1 x) * (pd₁ b1 x - pd₁ c1 x) +
          (pd₁ u2 x - pd₁ v2 x) * (b2 x - c2 x) + (u2 x - v2 x) * (pd₁ b2 x - pd₁ c2 x)) * b1 x -
        2 * ((u1 x - v1 x) * (b1 x - c1 x) + (u2 x - v2 x) * (b2 x - c2 x)) * pd₁ b1 x := by
      refine q1.deriv.trans ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hW, Prod.mk.eta]
      push_cast; ring
    have r2 : pd₂ P2 x = (2 * (u1 x - v1 x) * (pd₂ u1 x - pd₂ v1 x) +
        2 * (u2 x - v2 x) * (pd₂ u2 x - pd₂ v2 x) + 2 * (b1 x - c1 x) * (pd₂ b1 x - pd₂ c1 x) +
        2 * (b2 x - c2 x) * (pd₂ b2 x - pd₂ c2 x)) * u2 x + W x * pd₂ u2 x +
        2 * (pd₂ p x - pd₂ p' x) * (u2 x - v2 x) + 2 * (p x - p' x) * (pd₂ u2 x - pd₂ v2 x) -
        2 * ((pd₂ u1 x - pd₂ v1 x) * (b1 x - c1 x) + (u1 x - v1 x) * (pd₂ b1 x - pd₂ c1 x) +
          (pd₂ u2 x - pd₂ v2 x) * (b2 x - c2 x) + (u2 x - v2 x) * (pd₂ b2 x - pd₂ c2 x)) * b2 x -
        2 * ((u1 x - v1 x) * (b1 x - c1 x) + (u2 x - v2 x) * (b2 x - c2 x)) * pd₂ b2 x := by
      refine q2.deriv.trans ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hW, Prod.mk.eta]
      push_cast; ring
    have a1 := congrArg Prod.fst (e1 x)
    have a2 := congrArg Prod.snd (e1 x)
    have a3 := congrArg Prod.fst (e2 x)
    have a4 := congrArg Prod.snd (e2 x)
    have a1' := congrArg Prod.fst (e1' x)
    have a2' := congrArg Prod.snd (e1' x)
    have a3' := congrArg Prod.fst (e2' x)
    have a4' := congrArg Prod.snd (e2' x)
    simp only [adv, grad, Prod.fst_add, Prod.snd_add] at a1 a2 a3 a4 a1' a2' a3' a4'
    have g1 := dU x
    have g2 := dB x
    have g3 := dU' x
    have g4 := dB' x
    simp only [divg] at g1 g2 g3 g4
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM x
    have t1 := tri_le (x := u1 x - v1 x) (y := b1 x - c1 x) m5
    have t2 := tri_le (x := u1 x - v1 x) (y := b2 x - c2 x) m6
    have t3 := tri_le (x := u2 x - v2 x) (y := b1 x - c1 x) m7
    have t4 := tri_le (x := u2 x - v2 x) (y := b2 x - c2 x) m8
    have n : ∀ {z : ℝ}, |z| ≤ M → |-z| ≤ M := fun h => by rwa [abs_neg]
    have t5 := tri_le (x := u1 x - v1 x) (y := u1 x - v1 x) (n m1)
    have t6 := tri_le (x := u1 x - v1 x) (y := u2 x - v2 x) (n m2)
    have t7 := tri_le (x := u2 x - v2 x) (y := u1 x - v1 x) (n m3)
    have t8 := tri_le (x := u2 x - v2 x) (y := u2 x - v2 x) (n m4)
    have t9 := tri_le (x := b1 x - c1 x) (y := b1 x - c1 x) m1
    have t10 := tri_le (x := b1 x - c1 x) (y := b2 x - c2 x) m2
    have t11 := tri_le (x := b2 x - c2 x) (y := b1 x - c1 x) m3
    have t12 := tri_le (x := b2 x - c2 x) (y := b2 x - c2 x) m4
    have t13 := tri_le (x := b1 x - c1 x) (y := u1 x - v1 x) (n m5)
    have t14 := tri_le (x := b1 x - c1 x) (y := u2 x - v2 x) (n m6)
    have t15 := tri_le (x := b2 x - c2 x) (y := u1 x - v1 x) (n m7)
    have t16 := tri_le (x := b2 x - c2 x) (y := u2 x - v2 x) (n m8)
    have id : 2 * ((u1 x - v1 x) * ((a x).1 - (a' x).1) + (u2 x - v2 x) * ((a x).2 - (a' x).2) +
        (b1 x - c1 x) * ((b x).1 - (b' x).1) + (b2 x - c2 x) * ((b x).2 - (b' x).2)) =
        -pd₁ P1 x + -pd₂ P2 x + 2 * ((u1 x - v1 x) * (b1 x - c1 x) * pd₁ c1 x +
          (u1 x - v1 x) * (b2 x - c2 x) * pd₂ c1 x +
          (u2 x - v2 x) * (b1 x - c1 x) * pd₁ c2 x +
          (u2 x - v2 x) * (b2 x - c2 x) * pd₂ c2 x +
          (u1 x - v1 x) * (u1 x - v1 x) * -pd₁ v1 x +
          (u1 x - v1 x) * (u2 x - v2 x) * -pd₂ v1 x +
          (u2 x - v2 x) * (u1 x - v1 x) * -pd₁ v2 x +
          (u2 x - v2 x) * (u2 x - v2 x) * -pd₂ v2 x +
          (b1 x - c1 x) * (b1 x - c1 x) * pd₁ v1 x +
          (b1 x - c1 x) * (b2 x - c2 x) * pd₂ v1 x +
          (b2 x - c2 x) * (b1 x - c1 x) * pd₁ v2 x +
          (b2 x - c2 x) * (b2 x - c2 x) * pd₂ v2 x +
          (b1 x - c1 x) * (u1 x - v1 x) * -pd₁ c1 x +
          (b1 x - c1 x) * (u2 x - v2 x) * -pd₂ c1 x +
          (b2 x - c2 x) * (u1 x - v1 x) * -pd₁ c2 x +
          (b2 x - c2 x) * (u2 x - v2 x) * -pd₂ c2 x) := by
      rw [r1, r2]
      linear_combination 2 * (u1 x - v1 x) * (a1 - a1') + 2 * (u2 x - v2 x) * (a2 - a2') +
        2 * (b1 x - c1 x) * (a3 - a3') + 2 * (b2 x - c2 x) * (a4 - a4') + W x * g1 +
        2 * (p x - p' x) * (g1 - g3) -
        2 * ((u1 x - v1 x) * (b1 x - c1 x) + (u2 x - v2 x) * (b2 x - c2 x)) * g2
    have hWx : W x = (u1 x - v1 x) ^ 2 + (u2 x - v2 x) ^ 2 + (b1 x - c1 x) ^ 2 + (b2 x - c2 x) ^ 2 :=
      rfl
    change 2 * ((u1 x - v1 x) * ((a x).1 - (a' x).1) + (u2 x - v2 x) * ((a x).2 - (a' x).2) +
        (b1 x - c1 x) * ((b x).1 - (b' x).1) + (b2 x - c2 x) * ((b x).2 - (b' x).2)) ≤ _
    rw [id, hWx]
    linarith
  have cS : Continuous fun x => (8 * M * W x + -pd₁ P1 x) + -pd₂ P2 x := by
    have := cW.continuous
    have := continuous_pd₁ cP1
    have := continuous_pd₂ cP2
    fun_prop
  have h1 := cellI_mono hS cS key
  have h2 : cellI (fun x => (8 * M * W x + -pd₁ P1 x) + -pd₂ P2 x) = 8 * M * cellI W := by
    have k1 : Continuous fun x => 8 * M * W x := continuous_const.mul cW.continuous
    have k2 : Continuous fun x => -pd₁ P1 x := (continuous_pd₁ cP1).neg
    have k3 : Continuous fun x => -pd₂ P2 x := (continuous_pd₂ cP2).neg
    rw [cellI_add (F := fun x => 8 * M * W x + -pd₁ P1 x) (G := fun x => -pd₂ P2 x) (k1.add k2) k3,
      cellI_add (F := fun x => 8 * M * W x) (G := fun x => -pd₁ P1 x) k1 k2, cellI_const_mul,
      cellI_neg, cellI_neg, cellI_pd₁ cP1 pP1, cellI_pd₂ cP2 pP2]
    ring
  rw [h2] at h1
  exact h1

/-! ### Bounds for the first derivatives -/

theorem Periodic2.pd₁ {F : ℝ × ℝ → ℝ} (h : Periodic2 F) : Periodic2 (pd₁ F) := by
  intro x y
  constructor
  · change deriv (fun s => F (s, y)) (x + 2 * π) = deriv (fun s => F (s, y)) x
    rw [← deriv_comp_add_const]
    congr 1; funext s; exact (h s y).1
  · change deriv (fun s => F (s, y + 2 * π)) x = deriv (fun s => F (s, y)) x
    congr 1; funext s; exact (h s y).2

theorem Periodic2.pd₂ {F : ℝ × ℝ → ℝ} (h : Periodic2 F) : Periodic2 (pd₂ F) := by
  intro x y
  constructor
  · change deriv (fun s => F (x + 2 * π, s)) y = deriv (fun s => F (x, s)) y
    congr 1; funext s; exact (h x s).1
  · change deriv (fun s => F (x, s)) (y + 2 * π) = deriv (fun s => F (x, s)) y
    rw [← deriv_comp_add_const]
    congr 1; funext s; exact (h x s).2

theorem hasDerivAt_fst' {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_snd' {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_line₁ {V : ℝ × (ℝ × ℝ) → ℝ × ℝ} {V' : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {J : Set ℝ}
    {t : ℝ} (ht : t ∈ J) {x : ℝ × ℝ} (h : HasFDerivWithinAt V V' (J ×ˢ univ) (t, x)) :
    HasDerivAt (fun s => V (t, (s, x.2))) (V' (0, (1, 0))) x.1 := by
  have h1 : HasDerivAt (fun s : ℝ => ((t, (s, x.2)) : ℝ × (ℝ × ℝ))) (0, (1, 0)) x.1 :=
    (hasDerivAt_const x.1 t).prodMk ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  exact HasFDerivWithinAt.comp_hasDerivAt (t := J ×ˢ univ) x.1 h h1
    (Filter.Eventually.of_forall fun s => Set.mk_mem_prod ht (mem_univ _))

theorem hasDerivAt_line₂ {V : ℝ × (ℝ × ℝ) → ℝ × ℝ} {V' : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {J : Set ℝ}
    {t : ℝ} (ht : t ∈ J) {x : ℝ × ℝ} (h : HasFDerivWithinAt V V' (J ×ˢ univ) (t, x)) :
    HasDerivAt (fun s => V (t, (x.1, s))) (V' (0, (0, 1))) x.2 := by
  have h1 : HasDerivAt (fun s : ℝ => ((t, (x.1, s)) : ℝ × (ℝ × ℝ))) (0, (0, 1)) x.2 :=
    (hasDerivAt_const x.2 t).prodMk ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  exact HasFDerivWithinAt.comp_hasDerivAt (t := J ×ˢ univ) x.2 h h1
    (Filter.Eventually.of_forall fun s => Set.mk_mem_prod ht (mem_univ _))

theorem exists_bound_pd {T' τ : ℝ} (hτ : τ < T') {v : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hv : SmoothOn 1 (Ico 0 T') v) : ∃ M : ℝ, ∀ t ∈ Icc 0 τ, ∀ x,
      |pd₁ (fun y => (v t y).1) x| ≤ M ∧ |pd₂ (fun y => (v t y).1) x| ≤ M ∧
      |pd₁ (fun y => (v t y).2) x| ≤ M ∧ |pd₂ (fun y => (v t y).2) x| ≤ M := by
  rcases le_or_gt T' 0 with hT | hT
  · exact ⟨0, fun t ht => absurd (ht.1.trans ht.2) (by linarith)⟩
  set S : Set (ℝ × (ℝ × ℝ)) := Ico 0 T' ×ˢ univ with hS
  set V : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => v q.1 q.2 with hV
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T').prod uniqueDiffOn_univ
  have hc := hv.1.continuousOn_fderivWithin hu le_rfl
  have hsub : Icc 0 τ ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) ⊆ S :=
    prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt hτ⟩) (subset_univ _)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (hc.mono hsub)
  refine ⟨M, fun t ht => ?_⟩
  have htS : t ∈ Ico 0 T' := ⟨ht.1, ht.2.trans_lt hτ⟩
  have hd : ∀ x : ℝ × ℝ, HasFDerivWithinAt V (fderivWithin ℝ V S (t, x)) S (t, x) := fun x =>
    ((hv.1.differentiableOn one_ne_zero) (t, x) ⟨htS, mem_univ _⟩).hasFDerivWithinAt
  have e1 : ∀ x : ℝ × ℝ, HasDerivAt (fun s => v t (s, x.2)) (fderivWithin ℝ V S (t, x) (0, (1, 0)))
      x.1 := fun x => hasDerivAt_line₁ htS (hd x)
  have e2 : ∀ x : ℝ × ℝ, HasDerivAt (fun s => v t (x.1, s)) (fderivWithin ℝ V S (t, x) (0, (0, 1)))
      x.2 := fun x => hasDerivAt_line₂ htS (hd x)
  have hvp := hv.2 t htS
  have P1 : Periodic2 fun y => (v t y).1 := fun x y =>
    ⟨congrArg Prod.fst (hvp x y).1, congrArg Prod.fst (hvp x y).2⟩
  have P2 : Periodic2 fun y => (v t y).2 := fun x y =>
    ⟨congrArg Prod.snd (hvp x y).1, congrArg Prod.snd (hvp x y).2⟩
  have bd : ∀ (y : ℝ × ℝ) (w : ℝ × (ℝ × ℝ)), y.1 ∈ Icc (0 : ℝ) (2 * π) → y.2 ∈ Icc (0 : ℝ) (2 * π) →
      ‖w‖ ≤ 1 → ‖fderivWithin ℝ V S (t, y) w‖ ≤ M := by
    intro y w h1 h2 hw
    have h3 := hM (t, y) ⟨ht, h1, h2⟩
    calc _ ≤ ‖fderivWithin ℝ V S (t, y)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderivWithin ℝ V S (t, y)‖ * 1 := by gcongr
      _ ≤ M := by rw [mul_one]; exact h3
  have n1 : ‖((0, (1, 0)) : ℝ × (ℝ × ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have n2 : ‖((0, (0, 1)) : ℝ × (ℝ × ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨y, h1, h2, h3⟩ := P1.pd₁.exists_cell x
    rw [h3, show MHD.pd₁ (fun y => (v t y).1) y = _ from (hasDerivAt_fst' (e1 y)).deriv]
    exact (norm_fst_le _).trans (bd y _ h1 h2 n1)
  · obtain ⟨y, h1, h2, h3⟩ := P1.pd₂.exists_cell x
    rw [h3, show MHD.pd₂ (fun y => (v t y).1) y = _ from (hasDerivAt_fst' (e2 y)).deriv]
    exact (norm_fst_le _).trans (bd y _ h1 h2 n2)
  · obtain ⟨y, h1, h2, h3⟩ := P2.pd₁.exists_cell x
    rw [h3, show MHD.pd₁ (fun y => (v t y).2) y = _ from (hasDerivAt_snd' (e1 y)).deriv]
    exact (norm_snd_le _).trans (bd y _ h1 h2 n1)
  · obtain ⟨y, h1, h2, h3⟩ := P2.pd₂.exists_cell x
    rw [h3, show MHD.pd₂ (fun y => (v t y).2) y = _ from (hasDerivAt_snd' (e2 y)).deriv]
    exact (norm_snd_le _).trans (bd y _ h1 h2 n2)

/-! ### Uniqueness -/

theorem SmoothOn.hasDerivAt_time {T' : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothOn 1 (Ico 0 T') u)
    {t : ℝ} (ht : t ∈ Ioo 0 T') (x : ℝ × ℝ) :
    HasDerivAt (fun s => u s x) (derivWithin (fun s => u s x) (Ico 0 T') t) t := by
  have hn : Ico 0 T' ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
  have h1 : ContDiffOn ℝ 1 (fun s => u s x) (Ico 0 T') :=
    h.1.comp (f := fun s : ℝ => (s, x)) (contDiff_id.prodMk contDiff_const).contDiffOn
      fun s hs => ⟨hs, mem_univ _⟩
  exact ((h1.differentiableOn one_ne_zero) t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt.hasDerivAt hn

/-- **Uniqueness of `C¹` solutions.** -/
theorem IsSolution.unique {T' : ℝ} {f g u B u' B' : ℝ → ℝ × ℝ → ℝ × ℝ} {p p' : ℝ → ℝ × ℝ → ℝ}
    (h : IsSolution T' f g u B p) (h' : IsSolution T' f g u' B' p')
    (h0 : u 0 = u' 0) (h0' : B 0 = B' 0) :
    ∀ t ∈ Ico 0 T', u t = u' t ∧ B t = B' t := by
  intro t₀ ht₀
  set τ : ℝ := (t₀ + T') / 2 with hτ
  have hτ1 : t₀ < τ := by rw [hτ]; linarith [ht₀.2]
  have hτ2 : τ < T' := by rw [hτ]; linarith [ht₀.2]
  have hτ0 : 0 ≤ τ := ht₀.1.trans hτ1.le
  obtain ⟨M1, hM1⟩ := exists_bound_pd hτ2 h'.u_C1
  obtain ⟨M2, hM2⟩ := exists_bound_pd hτ2 h'.B_C1
  set M := max M1 M2 with hM
  set w := diffSq u B u' B' with hw
  have hsm : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (Ico 0 T' ×ˢ univ) := by
    have a1 := h.u_C1.1
    have a2 := h.B_C1.1
    have a3 := h'.u_C1.1
    have a4 := h'.B_C1.1
    exact ((((a1.fst.sub a3.fst).pow 2).add ((a1.snd.sub a3.snd).pow 2)).add
      ((a2.fst.sub a4.fst).pow 2)).add ((a2.snd.sub a4.snd).pow 2)
  have hper : ∀ t ∈ Ico 0 T', Periodic2 (w t) := by
    intro t ht x y
    simp only [hw, diffSq, (h.u_C1.2 t ht x y).1, (h.u_C1.2 t ht x y).2, (h.B_C1.2 t ht x y).1,
      (h.B_C1.2 t ht x y).2, (h'.u_C1.2 t ht x y).1, (h'.u_C1.2 t ht x y).2,
      (h'.B_C1.2 t ht x y).1, (h'.B_C1.2 t ht x y).2, and_self]
  have hwn : ∀ t x, 0 ≤ w t x := fun t x => by simp only [hw, diffSq]; positivity
  have hE : ∀ t ∈ Icc 0 τ, cellI (w t) = 0 := by
    refine eq_zero_of_deriv_le (E' := fun t => cellI (fun x => deriv (fun s => w s x) t))
      (K := 8 * M) (continuousOn_cellI hτ0 (hsm.continuousOn.mono
        (prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt hτ2⟩) subset_rfl))) ?_ ?_ ?_ fun t => cellI_nonneg (hwn t)
    · intro t ht
      exact hasDerivAt_cellI (isOpen_Ioo (a := (0 : ℝ)) (b := T'))
        (hsm.mono (prod_mono Ioo_subset_Ico_self subset_rfl)) ⟨ht.1, ht.2.trans hτ2⟩
    · intro t ht
      have ht' : t ∈ Ioo 0 T' := ⟨ht.1, ht.2.trans hτ2⟩
      have htI : t ∈ Ico 0 T' := ⟨ht.1.le, ht'.2⟩
      have htc : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2.le⟩
      set a := fun x => derivWithin (fun s => u s x) (Ico 0 T') t with ha
      set b := fun x => derivWithin (fun s => B s x) (Ico 0 T') t with hb
      set a' := fun x => derivWithin (fun s => u' s x) (Ico 0 T') t with ha'
      set b' := fun x => derivWithin (fun s => B' s x) (Ico 0 T') t with hb'
      have hd : ∀ x, deriv (fun s => w s x) t = 2 * (((u t x).1 - (u' t x).1) * ((a x).1 - (a' x).1) +
          ((u t x).2 - (u' t x).2) * ((a x).2 - (a' x).2) +
          ((B t x).1 - (B' t x).1) * ((b x).1 - (b' x).1) +
          ((B t x).2 - (B' t x).2) * ((b x).2 - (b' x).2)) := by
        intro x
        have d1 := h.u_C1.hasDerivAt_time ht' x
        have d2 := h.B_C1.hasDerivAt_time ht' x
        have d3 := h'.u_C1.hasDerivAt_time ht' x
        have d4 := h'.B_C1.hasDerivAt_time ht' x
        have := (((((hasDerivAt_fst' d1).sub (hasDerivAt_fst' d3)).pow 2).add
          (((hasDerivAt_snd' d1).sub (hasDerivAt_snd' d3)).pow 2)).add
          (((hasDerivAt_fst' d2).sub (hasDerivAt_fst' d4)).pow 2)).add
          (((hasDerivAt_snd' d2).sub (hasDerivAt_snd' d4)).pow 2)
        refine (show deriv (fun s => w s x) t = _ from this.deriv).trans ?_
        simp only [Pi.sub_apply, ha, hb, ha', hb']
        push_cast; ring
      have hcd : Continuous fun x => deriv (fun s => w s x) t := by
        have hJ3 : IsOpen (Ioo 0 T' ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
        have hsm' := hsm.mono (prod_mono (Ioo_subset_Ico_self (a := 0) (b := T')) (subset_refl univ))
        have e : (fun x => deriv (fun s => w s x) t) = fun x =>
            fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (t, x) (1, 0) := by
          funext x
          have hdd : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) => w q.1 q.2) (t, x) :=
            (hsm'.differentiableOn one_ne_zero).differentiableAt (hJ3.mem_nhds ⟨ht', mem_univ _⟩)
          exact (hdd.hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
        rw [e]
        exact ((hsm'.continuousOn_fderiv_of_isOpen hJ3 le_rfl).comp_continuous
          (f := fun x : ℝ × ℝ => (t, x)) (by fun_prop) fun x => ⟨ht', mem_univ _⟩).clm_apply
          continuous_const
      simp only [hd] at hcd ⊢
      refine energy_inequality (h.u_C1.contDiff_slice htI) (h.B_C1.contDiff_slice htI)
        (h'.u_C1.contDiff_slice htI) (h'.B_C1.contDiff_slice htI) (h.p_C1 t htI).1 (h'.p_C1 t htI).1
        (h.u_C1.2 t htI) (h.B_C1.2 t htI) (h'.u_C1.2 t htI) (h'.B_C1.2 t htI) (h.p_C1 t htI).2
        (h'.p_C1 t htI).2 (h.div_u t htI) (h.div_B t htI) (h'.div_u t htI) (h'.div_B t htI)
        (h.momentum t htI) (h.induction t htI) (h'.momentum t htI) (h'.induction t htI)
        (fun x => ?_) hcd
      obtain ⟨r1, r2, r3, r4⟩ := hM1 t htc x
      obtain ⟨r5, r6, r7, r8⟩ := hM2 t htc x
      have l1 : M1 ≤ M := le_max_left _ _
      have l2 : M2 ≤ M := le_max_right _ _
      exact ⟨r1.trans l1, r2.trans l1, r3.trans l1, r4.trans l1, r5.trans l2, r6.trans l2,
        r7.trans l2, r8.trans l2⟩
    · have : w 0 = fun _ => 0 := by
        funext x; simp [hw, diffSq, h0, h0']
      simp [this, cellI]
  have hwz : ∀ x, w t₀ x = 0 := by
    refine eq_zero_of_cellI_eq_zero ?_ (hper t₀ ht₀) (hwn t₀) (hE t₀ ⟨ht₀.1, hτ1.le⟩)
    exact hsm.continuousOn.comp_continuous (f := fun x : ℝ × ℝ => (t₀, x)) (by fun_prop)
      fun x => ⟨ht₀, mem_univ _⟩
  have hz : ∀ x, (u t₀ x).1 = (u' t₀ x).1 ∧ (u t₀ x).2 = (u' t₀ x).2 ∧ (B t₀ x).1 = (B' t₀ x).1 ∧
      (B t₀ x).2 = (B' t₀ x).2 := by
    intro x
    have h1 := hwz x
    simp only [hw, diffSq] at h1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply eq_of_sub_eq_zero <;> apply pow_eq_zero_iff (two_ne_zero) |>.1 <;>
    nlinarith [sq_nonneg ((u t₀ x).1 - (u' t₀ x).1), sq_nonneg ((u t₀ x).2 - (u' t₀ x).2),
      sq_nonneg ((B t₀ x).1 - (B' t₀ x).1), sq_nonneg ((B t₀ x).2 - (B' t₀ x).2)]
  exact ⟨funext fun x => Prod.ext (hz x).1 (hz x).2.1, funext fun x => Prod.ext (hz x).2.2.1 (hz x).2.2.2⟩

/-- A solution on `[0, T)` is a solution on `[0, T')` for `T' ≤ T`. -/
theorem IsSolution.mono {T T' : ℝ} (hT : T' ≤ T) {f g u B : ℝ → ℝ × ℝ → ℝ × ℝ} {p : ℝ → ℝ × ℝ → ℝ}
    (h : IsSolution T f g u B p) : IsSolution T' f g u B p := by
  have hs : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hT
  have hd : ∀ (v : ℝ → ℝ × ℝ → ℝ × ℝ), SmoothOn 1 (Ico 0 T) v → ∀ t ∈ Ico 0 T', ∀ x,
      derivWithin (fun s => v s x) (Ico 0 T') t = derivWithin (fun s => v s x) (Ico 0 T) t := by
    intro v hv t ht x
    have h1 : ContDiffOn ℝ 1 (fun s => v s x) (Ico 0 T) :=
      hv.1.comp (f := fun s : ℝ => (s, x)) (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs => ⟨hs, mem_univ _⟩
    exact ((h1.differentiableOn one_ne_zero) t (hs ht)).hasDerivWithinAt.mono hs |>.derivWithin
      (uniqueDiffOn_Ico 0 T' t ht)
  exact ⟨⟨h.u_C1.1.mono (prod_mono hs subset_rfl), fun t ht => h.u_C1.2 t (hs ht)⟩,
    ⟨h.B_C1.1.mono (prod_mono hs subset_rfl), fun t ht => h.B_C1.2 t (hs ht)⟩,
    fun t ht => h.p_C1 t (hs ht), fun t ht => h.div_u t (hs ht), fun t ht => h.div_B t (hs ht),
    fun t ht x => by rw [hd u h.u_C1 t ht x]; exact h.momentum t (hs ht) x,
    fun t ht x => by rw [hd B h.B_C1 t ht x]; exact h.induction t (hs ht) x⟩

end MHD
