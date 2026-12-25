/-
The Newtonian potential `u(t, x) = (2π)⁻¹ ∫ log|y| F(t, x - y) dy` of a smooth function `F(t, x)` whose
support in `x` is bounded, uniformly in `t`.  It is a smooth function of `(t, x)`, it commutes with all
the derivatives, and `Δu = F`.
-/
import Mhd.Skeleton.Pump
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Holder

open Set Filter Topology MeasureTheory Metric TauCeti
open scoped ContDiff Convolution

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The support of `F(t, x)` in `x` is contained in `|x₁|, |x₂| ≤ R`. -/
def SupX (R : ℝ) (F : SF3 𝕜) : Prop := ∀ t x y : ℝ, (R < |x| ∨ R < |y|) → F ![t, x, y] = 0

theorem pt3_cases (p : Pt 3) : ∃ t x y : ℝ, p = ![t, x, y] :=
  ⟨p 0, p 1, p 2, by ext i; fin_cases i <;> rfl⟩

theorem SupX.D {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (v : Pt 3) : SupX R (D v F) := by
  intro t x y hxy
  have ho : IsOpen {p : Pt 3 | R < |p 1| ∨ R < |p 2|} :=
    (isOpen_lt continuous_const (continuous_apply 1).abs).union
      (isOpen_lt continuous_const (continuous_apply 2).abs)
  have h1 : ⇑F =ᶠ[𝓝 ![t, x, y]] ⇑(0 : SF3 𝕜) := by
    filter_upwards [ho.mem_nhds hxy] with p hp
    obtain ⟨t', x', y', rfl⟩ := pt3_cases p
    exact h t' x' y' hp
  have h2 := (D_congr_of_eventuallyEq h1 v).eq_of_nhds
  rw [h2, map_zero]; rfl

theorem SupX.pd {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (i : Fin 3) : SupX R (pd i F) := h.D _

theorem SupX.mono {R R' : ℝ} {F : SF3 𝕜} (h : SupX R F) (hR : R ≤ R') : SupX R' F :=
  fun t x y hxy => h t x y (hxy.imp hR.trans_lt hR.trans_lt)

theorem SupX.add {R : ℝ} {F G : SF3 𝕜} (h : SupX R F) (h' : SupX R G) : SupX R (F + G) :=
  fun t x y hxy => by rw [coe_add, Pi.add_apply, h t x y hxy, h' t x y hxy, add_zero]

theorem SupX.mul_left {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (G : SF3 𝕜) : SupX R (G * F) :=
  fun t x y hxy => by rw [coe_mul, Pi.mul_apply, h t x y hxy, mul_zero]

/-- The function on `ℝ × ℂ` corresponding to `F(t, x)`. -/
def onC (F : SF3 𝕜) : SF (ℝ × ℂ) 𝕜 :=
  subst ![⟨fun q => q.1, contDiff_fst⟩, ⟨fun q => q.2.re, Complex.reCLM.contDiff.comp contDiff_snd⟩,
    ⟨fun q => q.2.im, Complex.imCLM.contDiff.comp contDiff_snd⟩] F

theorem onC_apply (F : SF3 𝕜) (t : ℝ) (w : ℂ) : onC F (t, w) = F ![t, w.re, w.im] := by
  rw [onC, subst_apply]
  congr 1
  ext i; fin_cases i <;> rfl

/-- The linear isomorphism between `(t, x)` and `(t, x₁ + i x₂)`. -/
def toC : Pt 3 →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.proj 0).prod
    ((ContinuousLinearMap.proj 1).smulRight (1 : ℂ) + (ContinuousLinearMap.proj 2).smulRight Complex.I)

theorem toC_apply (p : Pt 3) : toC p = (p 0, ⟨p 1, p 2⟩) := by
  refine Prod.ext rfl ?_
  change p 1 • (1 : ℂ) + p 2 • Complex.I = _
  apply Complex.ext <;> simp

theorem fderiv_onC (F : SF3 𝕜) (t : ℝ) (w : ℂ) (v : Pt 3) :
    fderiv ℝ (⇑(onC F)) (t, w) (toC v) = onC (D v F) (t, w) := by
  have h : comp (⇑toC) toC.contDiff (onC F) = F := by
    ext p
    obtain ⟨t, x, y, rfl⟩ := pt3_cases p
    rw [comp_apply, toC_apply, onC_apply]; rfl
  have h1 : D v (comp (⇑toC) toC.contDiff (onC F)) ![t, w.re, w.im] = D v F ![t, w.re, w.im] := by rw [h]
  rw [D_comp_apply, ContinuousLinearMap.fderiv, toC_apply] at h1
  rw [onC_apply, ← h1]
  rfl

theorem isCompact_box (R : ℝ) : IsCompact {w : ℂ | |w.re| ≤ R ∧ |w.im| ≤ R} := by
  have : {w : ℂ | |w.re| ≤ R ∧ |w.im| ≤ R} = Icc (-R) R ×ℂ Icc (-R) R := by
    ext w
    rw [mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, mem_Icc, abs_le, abs_le]
  rw [this]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem onC_eq_zero {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (t : ℝ) (w : ℂ)
    (hw : w ∉ {w : ℂ | |w.re| ≤ R ∧ |w.im| ≤ R}) : onC F (t, w) = 0 := by
  rw [onC_apply]
  refine h _ _ _ ?_
  rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hw
  exact hw

theorem hasCompactSupport_onC {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (t : ℝ) :
    HasCompactSupport fun w : ℂ => onC F (t, w) :=
  HasCompactSupport.intro (isCompact_box R) fun w hw => onC_eq_zero h t w hw

theorem contDiff_onC_slice (F : SF3 𝕜) (t : ℝ) : ContDiff ℝ ∞ fun w : ℂ => onC F (t, w) :=
  (onC F).contDiff.comp (contDiff_prodMk_right t)

/-- The potential, as a function on `ℝ × ℂ`. -/
def newtC (F : SF3 𝕜) (q : ℝ × ℂ) : 𝕜 := (planarNewtonianKernel ⋆ fun w : ℂ => onC F (q.1, w)) q.2

theorem contDiff_newtC {R : ℝ} {F : SF3 𝕜} (h : SupX R F) : ContDiff ℝ ∞ (newtC F) := by
  rw [← contDiffOn_univ, ← univ_prod_univ]
  exact contDiffOn_convolution_right_with_param (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
    (g := fun t w => onC F (t, w)) isOpen_univ (isCompact_box R) (fun t w _ hw => onC_eq_zero h t w hw)
    locallyIntegrable_planarNewtonianKernel ((onC F).contDiff.contDiffOn)

theorem hasFDerivAt_newtC {R : ℝ} {F : SF3 𝕜} (h : SupX R F) (q : ℝ × ℂ) (v : Pt 3) :
    fderiv ℝ (newtC F) q (toC v) = newtC (D v F) q := by
  have h1 := hasFDerivAt_convolution_right_with_param (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (f := planarNewtonianKernel)
    (g := fun t w => onC F (t, w)) isOpen_univ (isCompact_box R) (fun t w _ hw => onC_eq_zero h t w hw)
    locallyIntegrable_planarNewtonianKernel
    (((onC F).contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn) q (mem_univ _)
  have h2 : fderiv ℝ (newtC F) q = _ := h1.fderiv
  rw [h2]
  have hcont : Continuous fun w : ℂ => fderiv ℝ (⇑(onC F)) (q.1, w) :=
    ((onC F).contDiff.continuous_fderiv (by simp)).comp (Continuous.prodMk_right q.1)
  have hsupp : HasCompactSupport fun w : ℂ => fderiv ℝ (⇑(onC F)) (q.1, w) := by
    refine HasCompactSupport.intro (isCompact_box R) fun w hw => ?_
    have ho : IsOpen {p : ℝ × ℂ | p.2 ∉ {w : ℂ | |w.re| ≤ R ∧ |w.im| ≤ R}} :=
      (isCompact_box R).isClosed.isOpen_compl.preimage continuous_snd
    have e : ⇑(onC F) =ᶠ[𝓝 (q.1, w)] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hw] with p hp
      exact onC_eq_zero h p.1 p.2 hp
    rw [e.fderiv_eq]; simp
  have h3 := convolution_precompR_apply (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := planarNewtonianKernel) (g := fun w : ℂ => fderiv ℝ (⇑(onC F)) (q.1, w))
    locallyIntegrable_planarNewtonianKernel hsupp hcont q.2 (toC v)
  refine h3.trans ?_
  rw [newtC]
  congr 1
  ext w
  exact fderiv_onC F q.1 w v

open Classical in
/-- **The Newtonian potential** `(2π)⁻¹ ∫ log|y| F(t, x - y) dy`. -/
def newt (F : SF3 𝕜) : SF3 𝕜 :=
  if h : ∃ R, SupX R F then -⟨fun p => newtC F (toC p), (contDiff_newtC h.choose_spec).comp toC.contDiff⟩
  else 0

variable {R : ℝ} {F G : SF3 𝕜}

theorem newt_apply (h : SupX R F) (p : Pt 3) : newt F p = -newtC F (toC p) := by
  rw [newt, dite_eq_left ⟨R, h⟩]; rfl

theorem D_newt (h : SupX R F) (v : Pt 3) : D v (newt F) = newt (D v F) := by
  ext p
  rw [newt_apply (h.D v), ← hasFDerivAt_newtC h, newt, dite_eq_left ⟨R, h⟩, map_neg, coe_neg,
    Pi.neg_apply, D_apply]
  congr 1
  change fderiv ℝ (newtC F ∘ ⇑toC) p v = _
  rw [fderiv_comp p ((contDiff_newtC h).differentiable (by simp) _) toC.differentiableAt,
    ContinuousLinearMap.fderiv]
  rfl

theorem pd_newt (h : SupX R F) (i : Fin 3) : pd i (newt F) = newt (pd i F) := D_newt h _

theorem newtC_add (h : SupX R F) (h' : SupX R G) (q : ℝ × ℂ) :
    newtC (F + G) q = newtC F q + newtC G q := by
  have h1 := (hasCompactSupport_onC h q.1).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) locallyIntegrable_planarNewtonianKernel (contDiff_onC_slice F q.1).continuous
  have h2 := (hasCompactSupport_onC h' q.1).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) locallyIntegrable_planarNewtonianKernel (contDiff_onC_slice G q.1).continuous
  have h3 := h1.distrib_add h2
  have := congrFun h3 q.2
  exact this

theorem newt_add (h : SupX R F) (h' : SupX R G) : newt (F + G) = newt F + newt G := by
  ext p
  rw [newt_apply (h.add h'), coe_add, Pi.add_apply, newt_apply h, newt_apply h', newtC_add h h']
  ring

theorem newt_const_mul (h : SupX R F) (c : 𝕜) : newt (const c * F) = const c * newt F := by
  ext p
  have e : ∀ G : SF3 𝕜, (const c * G : SF3 𝕜) p = c * G p := fun _ => rfl
  rw [newt_apply (h.mul_left _), e, newt_apply h, mul_neg]
  congr 1
  rw [newtC, newtC, convolution_def, convolution_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change planarNewtonianKernel w • (c * onC F _) = c * (planarNewtonianKernel w • onC F _)
  rw [mul_smul_comm]

/-- **`Δu = F`.** -/
theorem lap_newt (h : SupX R F) : lap (newt F) = F := by
  ext p
  obtain ⟨t, x, y, rfl⟩ := pt3_cases p
  -- the potential at the time `t`, as a function on `ℂ`
  set u : ℂ → 𝕜 := planarNewtonianKernel ⋆ fun w : ℂ => onC F (t, w) with hu
  have hc := hasCompactSupport_onC h t
  have hL := laplacian_planarNewtonianKernel_convolution
    ((contDiff_onC_slice F t).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hc
  have hL1 := congrFun hL ⟨x, y⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hL1
  -- derivatives of the slices
  have hd : ∀ (G : SF3 𝕜) (_ : SupX R G) (v : Pt 3), v 0 = 0 → ∀ w : ℂ,
      HasFDerivAt (fun w : ℂ => newtC G (t, w))
        ((fderiv ℝ (newtC G) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w ∧
      ((fderiv ℝ (newtC G) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) ⟨v 1, v 2⟩ =
        newtC (D v G) (t, w) := by
    intro G hG v hv w
    refine ⟨((contDiff_newtC hG).differentiable (by simp) _).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right t w), ?_⟩
    rw [← hasFDerivAt_newtC hG, toC_apply, hv]
    rfl
  have h2 : ∀ (v : Pt 3), v 0 = 0 → iteratedFDeriv ℝ 2 u ⟨x, y⟩ ![⟨v 1, v 2⟩, ⟨v 1, v 2⟩] =
      newtC (D v (D v F)) (t, ⟨x, y⟩) := by
    intro v hv
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ u) ⟨x, y⟩ ⟨v 1, v 2⟩ ⟨v 1, v 2⟩ = _
    have e1 : ∀ w, fderiv ℝ u w ⟨v 1, v 2⟩ = newtC (D v F) (t, w) := by
      intro w
      have := hd F h v hv w
      rw [show fderiv ℝ u w = _ from this.1.fderiv, this.2]
    have hu2 : ContDiff ℝ 2 u := contDiff_planarNewtonianKernel_convolution (k := 2)
      ((contDiff_onC_slice F t).of_le (by simp)) hc
    have e2 : fderiv ℝ (fderiv ℝ u) ⟨x, y⟩ ⟨v 1, v 2⟩ ⟨v 1, v 2⟩ =
        fderiv ℝ (fun w => fderiv ℝ u w ⟨v 1, v 2⟩) ⟨x, y⟩ ⟨v 1, v 2⟩ := by
      have h3 : DifferentiableAt ℝ (fderiv ℝ u) ⟨x, y⟩ :=
        ((hu2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
      rw [fderiv_clm_apply h3 (differentiableAt_const _)]
      simp
    rw [e2]
    simp only [e1]
    have := hd (D v F) (h.D v) v hv ⟨x, y⟩
    rw [this.1.fderiv, this.2]
  have a1 := h2 (Pi.single 1 1) (by simp)
  have a2 := h2 (Pi.single 2 1) (by simp)
  have b1 : (⟨(Pi.single 1 (1 : ℝ) : Pt 3) 1, (Pi.single 1 (1 : ℝ) : Pt 3) 2⟩ : ℂ) = 1 := by
    apply Complex.ext <;> simp
  have b2 : (⟨(Pi.single 2 (1 : ℝ) : Pt 3) 1, (Pi.single 2 (1 : ℝ) : Pt 3) 2⟩ : ℂ) = Complex.I := by
    apply Complex.ext <;> simp
  rw [b1] at a1
  rw [b2] at a2
  change iteratedFDeriv ℝ 2 u ⟨x, y⟩ ![1, 1] + iteratedFDeriv ℝ 2 u ⟨x, y⟩ ![Complex.I, Complex.I] =
    -onC F (t, ⟨x, y⟩) at hL1
  rw [a1, a2] at hL1
  have e3 : lap (newt F) ![t, x, y] = newt (pd 1 (pd 1 F)) ![t, x, y] + newt (pd 2 (pd 2 F)) ![t, x, y] := by
    rw [lap, pd_newt h, pd_newt h, pd_newt (h.pd 1), pd_newt (h.pd 2)]; rfl
  rw [e3, newt_apply ((h.pd 1).pd 1), newt_apply ((h.pd 2).pd 2), toC_apply]
  have hL2 : newtC (D (Pi.single 1 1) (D (Pi.single 1 1) F)) (t, ⟨x, y⟩) +
      newtC (D (Pi.single 2 1) (D (Pi.single 2 1) F)) (t, ⟨x, y⟩) = -F ![t, x, y] := by
    rw [hL1, onC_apply]
  change -newtC (D (Pi.single 1 1) (D (Pi.single 1 1) F)) (t, ⟨x, y⟩) +
    -newtC (D (Pi.single 2 1) (D (Pi.single 2 1) F)) (t, ⟨x, y⟩) = _
  linear_combination (-1 : 𝕜) * hL2

/-- An absolute constant: the integral of the kernel on the unit disc. -/
def knewt : ℝ := ∫ z, ‖(closedBall (0 : ℂ) 1).indicator planarNewtonianKernel z‖

theorem knewt_nonneg : 0 ≤ knewt := integral_nonneg fun _ => norm_nonneg _

theorem integral_kernel_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ z, ‖(closedBall (0 : ℂ) ρ).indicator planarNewtonianKernel z‖ ≤ knewt + ρ ^ 3 := by
  have hπ := Real.pi_pos
  have h1 : ∀ z, ‖(closedBall (0 : ℂ) ρ).indicator planarNewtonianKernel z‖ ≤
      ‖(closedBall (0 : ℂ) 1).indicator planarNewtonianKernel z‖ +
        (closedBall (0 : ℂ) ρ).indicator (fun _ => (2 * Real.pi)⁻¹ * ρ) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) ρ
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      by_cases hz1 : z ∈ closedBall (0 : ℂ) 1
      · rw [indicator_of_mem hz1]
        have : 0 ≤ (2 * Real.pi)⁻¹ * ρ := by positivity
        linarith
      · rw [indicator_of_notMem hz1, norm_zero, zero_add, norm_planarNewtonianKernel]
        rw [mem_closedBall_zero_iff, not_le] at hz1
        rw [mem_closedBall_zero_iff] at hz
        gcongr
        rw [abs_of_nonneg (Real.log_nonneg hz1.le)]
        exact ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hz
    · rw [indicator_of_notMem hz, norm_zero, indicator_of_notMem hz, add_zero]
      exact norm_nonneg _
  have hi : Integrable ((closedBall (0 : ℂ) ρ).indicator (fun _ => (2 * Real.pi)⁻¹ * ρ)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  refine (integral_mono (integrable_indicator_planarNewtonianKernel ρ).norm
    ((integrable_indicator_planarNewtonianKernel 1).norm.add hi) h1).trans ?_
  have e : (∫ z, (‖(closedBall (0 : ℂ) 1).indicator planarNewtonianKernel z‖ +
      (closedBall (0 : ℂ) ρ).indicator (fun _ => (2 * Real.pi)⁻¹ * ρ) z)) =
      knewt + ∫ z, (closedBall (0 : ℂ) ρ).indicator (fun _ => (2 * Real.pi)⁻¹ * ρ) z :=
    integral_add (integrable_indicator_planarNewtonianKernel 1).norm hi
  change (∫ z, (‖(closedBall (0 : ℂ) 1).indicator planarNewtonianKernel z‖ +
      (closedBall (0 : ℂ) ρ).indicator (fun _ => (2 * Real.pi)⁻¹ * ρ) z)) ≤ _
  rw [e, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have hv : (volume : Measure ℂ).real (closedBall (0 : ℂ) ρ) = ρ ^ 2 * Real.pi := by
    rw [Measure.real, Complex.volume_closedBall]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ρ)]
  rw [hv]
  have : ρ ^ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ρ) = ρ ^ 3 / 2 := by field_simp
  rw [this]
  have : 0 ≤ ρ ^ 3 := by positivity
  linarith

/-- The bound for the potential. -/
theorem norm_newt_le (h : SupX R F) {t x y R' B : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (hx : |x| ≤ R')
    (hy : |y| ≤ R') (hB : ∀ x' y', ‖F ![t, x', y']‖ ≤ B) :
    ‖newt F ![t, x, y]‖ ≤ (knewt + (2 * R + 2 * R') ^ 3) * B := by
  rw [newt_apply h, norm_neg, toC_apply]
  have hn : ∀ (w : ℂ) (r : ℝ), |w.re| ≤ r → |w.im| ≤ r → ‖w‖ ≤ 2 * r := fun w r h1 h2 =>
    (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
  have h1 := norm_planarNewtonianKernel_convolution_le (f := fun w : ℂ => onC F (t, w)) (c := 0)
    (r := 2 * R) (R := 2 * R') (w := ⟨x, y⟩) (M := B) (fun w hw => ?_) (fun w => ?_) ?_
  · refine h1.trans ?_
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
    gcongr
    exact integral_kernel_le (by linarith)
  · by_contra hw'
    refine hw ?_
    refine onC_eq_zero h t w fun hw2 => hw' ?_
    rw [mem_closedBall_zero_iff]
    exact hn w R hw2.1 hw2.2
  · change ‖onC F (t, w)‖ ≤ B
    rw [onC_apply]; exact hB _ _
  · rw [mem_closedBall_zero_iff]; exact hn _ _ hx hy

theorem newt_conj (h : SupX R F) : newt (SF.conj F) = SF.conj (newt F) := by
  have h' : SupX R (SF.conj F) := fun t x y hxy => by rw [conj_apply, h t x y hxy, map_zero]
  ext p
  rw [conj_apply, newt_apply h, newt_apply h', map_neg]
  congr 1
  rw [newtC, newtC, convolution_def, convolution_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change planarNewtonianKernel w • (starRingEnd 𝕜) (onC F _) =
    (starRingEnd 𝕜) (planarNewtonianKernel w • onC F _)
  rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, map_mul, RCLike.conj_ofReal]

/-- The reflection `F(t, -x)`. -/
def rfl3 : SF3 𝕜 →+* SF3 𝕜 := subst ![X 0, -X 1, -X 2]

theorem rfl3_vec (F : SF3 𝕜) (t x y : ℝ) : rfl3 F ![t, x, y] = F ![t, -x, -y] := by
  rw [rfl3, subst_apply]
  congr 1
  ext i; fin_cases i <;> rfl

theorem newt_rfl3 (h : SupX R F) : newt (rfl3 F) = rfl3 (newt F) := by
  have h' : SupX R (rfl3 F) := fun t x y hxy => by
    rw [rfl3_vec]; exact h _ _ _ (by simpa using hxy)
  ext p
  obtain ⟨t, x, y, rfl⟩ := pt3_cases p
  rw [rfl3_vec, newt_apply h, newt_apply h', toC_apply, toC_apply]
  congr 1
  rw [newtC, newtC, convolution_def, convolution_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change planarNewtonianKernel (-w) • onC (rfl3 F) (t, ⟨x, y⟩ - -w) =
    planarNewtonianKernel w • onC F (t, ⟨-x, -y⟩ - w)
  rw [planarNewtonianKernel_neg, onC_apply, onC_apply, rfl3_vec]
  have e1 : -((⟨x, y⟩ : ℂ) - -w).re = ((⟨-x, -y⟩ : ℂ) - w).re := by
    change -(x - -w.re) = -x - w.re; ring
  have e2 : -((⟨x, y⟩ : ℂ) - -w).im = ((⟨-x, -y⟩ : ℂ) - w).im := by
    change -(y - -w.im) = -y - w.im; ring
  rw [e1, e2]

end MHD
