/-
Integral operators on smooth functions: integrals depending on parameters, primitives in one of the
variables, and convolutions with a kernel in one of the variables.
-/
import Mhd.Calc.Coord
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace MHD

namespace SF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The function `x ↦ ∫_a^b H(x, s) ds`. -/
def intPar (a b : ℝ) (H : SF (E × ℝ) 𝕜) : SF E 𝕜 :=
  ⟨fun x => ∫ s in a..b, H (x, s), H.contDiff.parametric_intervalIntegral⟩

theorem intPar_apply (a b : ℝ) (H : SF (E × ℝ) 𝕜) (x : E) :
    intPar a b H x = ∫ s in a..b, H (x, s) := rfl

theorem intervalIntegrable_right (H : SF (E × ℝ) 𝕜) (x : E) (a b : ℝ) :
    IntervalIntegrable (fun s => H (x, s)) volume a b :=
  (H.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable _ _

theorem D_intPar (a b : ℝ) (H : SF (E × ℝ) 𝕜) (v : E) :
    D v (intPar a b H) = intPar a b (D (v, 0) H) := by
  ext x
  have hd : ∀ s : ℝ, HasFDerivAt (fun y => H (y, s))
      ((fderiv ℝ (⇑H) (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := fun s =>
    (H.differentiableAt (x, s)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun y s => H (y, s)) (x₀ := x) (u := Set.univ) Filter.univ_mem (a := a) (b := b)
    ((H.contDiff.of_le (by simp)).contDiffOn)
  rw [D_apply, intPar_apply]
  change fderiv ℝ (fun y => ∫ s in a..b, H (y, s)) x v = _
  rw [h.fderiv]
  simp only [fun s => (hd s).fderiv]
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · refine Continuous.intervalIntegrable ?_ _ _
    have h1 : Continuous fun s : ℝ => fderiv ℝ (⇑H) (x, s) :=
      (H.contDiff.continuous_fderiv (by simp)).comp (Continuous.prodMk_right x)
    exact h1.clm_comp continuous_const

theorem intPar_add (a b : ℝ) (H K : SF (E × ℝ) 𝕜) :
    intPar a b (H + K) = intPar a b H + intPar a b K := by
  ext x
  exact intervalIntegral.integral_add (H.intervalIntegrable_right x a b)
    (K.intervalIntegrable_right x a b)

theorem intPar_const_mul (a b : ℝ) (c : 𝕜) (H : SF (E × ℝ) 𝕜) :
    intPar a b (const c * H) = const c * intPar a b H := by
  ext x
  exact intervalIntegral.integral_const_mul c _

theorem norm_intPar_le {a b : ℝ} {H : SF (E × ℝ) 𝕜} {x : E} {B : ℝ}
    (h : ∀ s ∈ Set.uIoc a b, ‖H (x, s)‖ ≤ B) : ‖intPar a b H x‖ ≤ B * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const h

/-! ### Primitives -/

/-- The point `x` with the coordinate number `i` replaced by `s`, as a smooth map of `(x, s)`. -/
theorem contDiff_update (i : Fin n) :
    ContDiff ℝ ∞ (fun q : Pt n × ℝ => Function.update q.1 i q.2) := by
  rw [contDiff_pi]
  intro j
  by_cases h : j = i
  · subst h
    simpa using contDiff_snd
  · simp only [Function.update_of_ne h]
    exact (X j).contDiff.comp contDiff_fst

theorem contDiff_comp_update (i : Fin n) (F : SF (Pt n) 𝕜) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Function.uncurry fun (x : Pt n) (s : ℝ) =>
      F (Function.update x i s)) := by
  have h := F.contDiff.comp (contDiff_update i)
  exact h

theorem contDiff_prim_aux₂ (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) :
    ContDiff ℝ ∞ (fun p : Pt n × ℝ => ∫ s in a..p.2, F (Function.update p.1 i s)) :=
  intervalIntegral.contDiff_parametric_primitive_of_contDiff (contDiff_comp_update i F) a

theorem contDiff_prodMk_coord (i : Fin n) : ContDiff ℝ ∞ (fun x : Pt n => (x, x i)) := by
  have h := (X i).contDiff
  exact ContDiff.prodMk contDiff_id h

theorem contDiff_prim_aux (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) :
    ContDiff ℝ ∞ (fun x : Pt n => ∫ s in a..x i, F (Function.update x i s)) := by
  have h := (contDiff_prim_aux₂ i a F).comp (contDiff_prodMk_coord i)
  exact h

/-- The primitive `x ↦ ∫_a^{x_i} F(x₀, …, s, …, x_{n-1}) ds` in the variable number `i`. -/
def prim (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) : SF (Pt n) 𝕜 :=
  ⟨fun x => ∫ s in a..x i, F (Function.update x i s), contDiff_prim_aux i a F⟩

theorem prim_apply (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) (x : Pt n) :
    prim i a F x = ∫ s in a..x i, F (Function.update x i s) := rfl

theorem D_prim (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) (v x : Pt n) :
    D v (prim i a F) x = (v i : ℝ) • F x +
      ∫ s in a..x i, fderiv ℝ (⇑F) (Function.update x i s) (Function.update v i 0) := by
  have hf : ∀ (y : Pt n) (s : ℝ), HasFDerivAt (fun y => F (Function.update y i s))
      ((fderiv ℝ (⇑F) (Function.update y i s)).comp
        (ContinuousLinearMap.pi fun j =>
          if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) y := by
    intro y s
    refine (F.differentiableAt _).hasFDerivAt.comp y ?_
    rw [hasFDerivAt_pi']
    intro j
    by_cases h : j = i
    · subst h
      simpa using hasFDerivAt_const s y
    · simp only [Function.update_of_ne h]
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt (x := y)
      refine this.congr_fderiv ?_
      ext w
      simp [h]
  have hc : Continuous (Function.uncurry fun (y : Pt n) (s : ℝ) =>
      (fderiv ℝ (⇑F) (Function.update y i s)).comp
        (ContinuousLinearMap.pi fun j =>
          if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) := by
    have h1 : Continuous fun q : Pt n × ℝ => fderiv ℝ (⇑F) (Function.update q.1 i q.2) :=
      (F.contDiff.continuous_fderiv (by simp)).comp (contDiff_update i).continuous
    exact h1.clm_comp continuous_const
  have hcf : Continuous (Function.uncurry fun (y : Pt n) (s : ℝ) => F (Function.update y i s)) :=
    F.continuous.comp (contDiff_update i).continuous
  have h := intervalIntegral.hasFDerivAt_parametric_primitive_comp (x₀ := x) a hcf hf hc
    (c := fun y => y i)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x))
  rw [D_apply]
  change fderiv ℝ (fun y => ∫ s in a..y i, F (Function.update y i s)) x v = _
  rw [h.fderiv]
  have hint : IntervalIntegrable (fun s => (fderiv ℝ (⇑F) (Function.update x i s)).comp
        (ContinuousLinearMap.pi fun j =>
          if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j))
      volume a (x i) := (hc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _
  rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hint, add_comm]
  congr 1
  · simp [Function.update_eq_self]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The derivative of the primitive in its own variable is the function. -/
@[simp] theorem pd_prim_self (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) : pd i (prim i a F) = F := by
  ext x
  rw [pd_eq, D_prim]
  have : Function.update (Pi.single i (1 : ℝ) : Pt n) i 0 = 0 := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp [this]

/-- The primitive in one variable commutes with the derivatives in the other ones. -/
theorem pd_prim_ne {i j : Fin n} (h : j ≠ i) (a : ℝ) (F : SF (Pt n) 𝕜) :
    pd j (prim i a F) = prim i a (pd j F) := by
  ext x
  rw [pd_eq, D_prim]
  have h1 : Function.update (Pi.single j (1 : ℝ) : Pt n) i 0 = Pi.single j 1 := by
    ext l; by_cases hl : l = i
    · subst hl; simp [Ne.symm h]
    · simp [hl]
  rw [h1]
  simp only [Pi.single_eq_of_ne (Ne.symm h), zero_smul, zero_add]
  rfl

theorem prim_add (i : Fin n) (a : ℝ) (F G : SF (Pt n) 𝕜) :
    prim i a (F + G) = prim i a F + prim i a G := by
  ext x
  refine intervalIntegral.integral_add ?_ ?_ <;>
  exact (Continuous.comp (SF.continuous _)
    ((contDiff_update i).continuous.comp (Continuous.prodMk_right x))).intervalIntegrable _ _

theorem prim_const_mul (i : Fin n) (a : ℝ) (c : 𝕜) (F : SF (Pt n) 𝕜) :
    prim i a (const c * F) = const c * prim i a F := by
  ext x
  exact intervalIntegral.integral_const_mul c _

theorem prim_neg (i : Fin n) (a : ℝ) (F : SF (Pt n) 𝕜) : prim i a (-F) = -prim i a F := by
  ext x
  exact intervalIntegral.integral_neg

theorem norm_prim_le {i : Fin n} {a : ℝ} {F : SF (Pt n) 𝕜} {x : Pt n} {B : ℝ}
    (h : ∀ s ∈ Set.uIoc a (x i), ‖F (Function.update x i s)‖ ≤ B) :
    ‖prim i a F x‖ ≤ B * |x i - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const h

/-- The primitive vanishes at its base point. -/
theorem prim_base {i : Fin n} {a : ℝ} (F : SF (Pt n) 𝕜) {x : Pt n} (h : x i = a) :
    prim i a F x = 0 := by
  rw [prim_apply, h, intervalIntegral.integral_same]

/-! ### Convolutions in one variable -/

/-- The operator `F ↦ ∫_a^b K(s) F(x + s e_i) ds`. -/
def kerOp (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt n) 𝕜) : SF (Pt n) 𝕜 :=
  intPar a b (comp (fun q : Pt n × ℝ => q.2) contDiff_snd K *
    comp (fun q : Pt n × ℝ => q.1 + q.2 • Pi.single i (1 : ℝ))
      (contDiff_fst.add (contDiff_snd.smul contDiff_const)) F)

theorem kerOp_apply (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt n) 𝕜) (x : Pt n) :
    kerOp i a b K F x = ∫ s in a..b, K s * F (x + s • Pi.single i (1 : ℝ)) := rfl

/-- Convolutions commute with all the derivatives. -/
theorem D_kerOp (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt n) 𝕜) (v : Pt n) :
    D v (kerOp i a b K F) = kerOp i a b K (D v F) := by
  rw [kerOp, D_intPar, kerOp]
  congr 1
  rw [D_mul]
  ext q
  have h1 : D ((v, 0) : Pt n × ℝ) (comp (fun q : Pt n × ℝ => q.2) contDiff_snd K) q = 0 := by
    rw [D_comp_apply]
    have : fderiv ℝ (fun q : Pt n × ℝ => q.2) q (v, 0) = 0 := by
      rw [show (fun q : Pt n × ℝ => q.2) = ⇑(ContinuousLinearMap.snd ℝ (Pt n) ℝ) from rfl,
        ContinuousLinearMap.fderiv]
      rfl
    rw [this, map_zero]
  have h2 : fderiv ℝ (fun q : Pt n × ℝ => q.1 + q.2 • (Pi.single i (1 : ℝ) : Pt n)) q (v, 0)
      = v := by
    have : HasFDerivAt (fun q : Pt n × ℝ => q.1 + q.2 • (Pi.single i (1 : ℝ) : Pt n))
        (ContinuousLinearMap.fst ℝ (Pt n) ℝ +
          (ContinuousLinearMap.snd ℝ (Pt n) ℝ).smulRight (Pi.single i (1 : ℝ) : Pt n)) q :=
      (ContinuousLinearMap.fst ℝ (Pt n) ℝ +
          (ContinuousLinearMap.snd ℝ (Pt n) ℝ).smulRight (Pi.single i (1 : ℝ) : Pt n)).hasFDerivAt
    rw [this.fderiv]
    simp
  simp only [coe_add, coe_mul, Pi.add_apply, Pi.mul_apply, h1, mul_zero, add_zero]
  rw [D_comp_apply, h2]
  rfl

theorem pd_kerOp (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt n) 𝕜) (j : Fin n) :
    pd j (kerOp i a b K F) = kerOp i a b K (pd j F) := D_kerOp i a b K F _

theorem pdw_kerOp (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt n) 𝕜) (w : List (Fin n)) :
    pdw w (kerOp i a b K F) = kerOp i a b K (pdw w F) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [pdw_cons, ih, pd_kerOp, pdw_cons]

theorem kerOp_add (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (F G : SF (Pt n) 𝕜) :
    kerOp i a b K (F + G) = kerOp i a b K F + kerOp i a b K G := by
  rw [kerOp, map_add, mul_add, intPar_add]; rfl

theorem kerOp_const_mul (i : Fin n) (a b : ℝ) (K : SF ℝ 𝕜) (c : 𝕜) (F : SF (Pt n) 𝕜) :
    kerOp i a b K (const c * F) = const c * kerOp i a b K F := by
  rw [kerOp, map_mul, comp_const, mul_left_comm, intPar_const_mul]; rfl

theorem norm_kerOp_le {i : Fin n} {a b : ℝ} {K : SF ℝ 𝕜} {F : SF (Pt n) 𝕜} {x : Pt n} {M B : ℝ}
    (hK : ∀ s ∈ Set.uIoc a b, ‖K s‖ ≤ M)
    (hF : ∀ s ∈ Set.uIoc a b, ‖F (x + s • Pi.single i (1 : ℝ))‖ ≤ B) :
    ‖kerOp i a b K F x‖ ≤ M * B * |b - a| := by
  refine norm_intPar_le fun s hs => ?_
  change ‖K s * F (x + s • Pi.single i (1 : ℝ))‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (hK s hs) (hF s hs) (norm_nonneg _) ((norm_nonneg _).trans (hK s hs))

end SF

end MHD
