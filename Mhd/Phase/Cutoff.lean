/-
Cut-off functions, and functions with bounded support in the slow variables `z`.
-/
import Mhd.Phase.Average

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Cut-off functions -/

/-- An even cut-off function: `1` if `|s| ≤ r` and `0` if `|s| ≥ R`. -/
def cut (r R : ℝ) : SF ℝ ℝ :=
  ⟨fun s => Real.smoothTransition ((R ^ 2 - s ^ 2) / (R ^ 2 - r ^ 2)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)⟩

theorem cut_apply (r R s : ℝ) :
    cut r R s = Real.smoothTransition ((R ^ 2 - s ^ 2) / (R ^ 2 - r ^ 2)) := rfl

theorem cut_neg (r R s : ℝ) : cut r R (-s) = cut r R s := by rw [cut_apply, cut_apply, neg_sq]

theorem cut_nonneg (r R s : ℝ) : 0 ≤ cut r R s := Real.smoothTransition.nonneg _
theorem cut_le_one (r R s : ℝ) : cut r R s ≤ 1 := Real.smoothTransition.le_one _

theorem cut_eq_one {r R s : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hs : |s| ≤ r) : cut r R s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : s ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h2 : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr two_ne_zero
  rw [le_div_iff₀ (by linarith)]; linarith

theorem cut_eq_zero {r R s : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hs : R ≤ |s|) : cut r R s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : R ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (hr.trans hrR.le) hs 2
  have h2 : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr two_ne_zero
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- A cut-off in the slow variables. -/
def cutz (r R : ℝ) : SF (Pt 4) ℝ := lift 1 (cut r R) * lift 2 (cut r R)

theorem cutz_vec (r R t x y θ : ℝ) : cutz r R ![t, x, y, θ] = cut r R x * cut r R y := rfl

theorem slow_cutz (r R : ℝ) : Slow (cutz r R) :=
  Slow.mul (pd_lift_ne (by decide) _) (pd_lift_ne (by decide) _)

theorem rfl4_cutz (r R : ℝ) : rfl4 (cutz r R) = cutz r R := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [rfl4_vec, cutz_vec, cutz_vec, cut_neg, cut_neg]

/-- `χ₂`: equal to `1` if `|z₁|, |z₂| ≤ 2` and supported in `|z₁|, |z₂| ≤ 3`. -/
def chi2 : SF (Pt 4) ℝ := cutz 2 3
/-- `χ₁`: equal to `1` if `|z₁|, |z₂| ≤ 1/2` and supported in `|z₁|, |z₂| ≤ 1`. -/
def chi1 : SF (Pt 4) ℝ := cutz (1 / 2) 1

/-! ### Supports in `z` -/

/-- The support of `F(t, z, θ)` in `z` is contained in `|z₁|, |z₂| ≤ R`. -/
def SupZ (R : ℝ) (F : SF (Pt 4) 𝕜) : Prop := ∀ t x y θ : ℝ, (R < |x| ∨ R < |y|) → F ![t, x, y, θ] = 0

namespace SupZ

variable {R R' : ℝ} {F G : SF (Pt 4) 𝕜}

theorem isOpen_compl (R : ℝ) : IsOpen {p : Pt 4 | R < |p 1| ∨ R < |p 2|} :=
  (isOpen_lt continuous_const (continuous_apply 1).abs).union
    (isOpen_lt continuous_const (continuous_apply 2).abs)

theorem apply (h : SupZ R F) {p : Pt 4} (hp : R < |p 1| ∨ R < |p 2|) : F p = 0 := by
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  exact h t x y θ hp

theorem eventuallyEq (h : SupZ R F) {p : Pt 4} (hp : R < |p 1| ∨ R < |p 2|) :
    ⇑F =ᶠ[𝓝 p] ⇑(0 : SF (Pt 4) 𝕜) := by
  filter_upwards [(isOpen_compl R).mem_nhds hp] with q hq
  exact h.apply hq

theorem pd (h : SupZ R F) (i : Fin 4) : SupZ R (pd i F) := by
  intro t x y θ hxy
  have h2 := (D_congr_of_eventuallyEq (h.eventuallyEq (p := ![t, x, y, θ]) hxy)
    (Pi.single i 1)).eq_of_nhds
  rw [pd_eq, h2, map_zero]; rfl

theorem mono (h : SupZ R F) (hR : R ≤ R') : SupZ R' F :=
  fun t x y θ hxy => h t x y θ (hxy.imp hR.trans_lt hR.trans_lt)
theorem zero : SupZ R (0 : SF (Pt 4) 𝕜) := fun _ _ _ _ _ => rfl
theorem add (h : SupZ R F) (h' : SupZ R G) : SupZ R (F + G) :=
  fun t x y θ hxy => by rw [coe_add, Pi.add_apply, h t x y θ hxy, h' t x y θ hxy, add_zero]
theorem neg (h : SupZ R F) : SupZ R (-F) :=
  fun t x y θ hxy => by rw [coe_neg, Pi.neg_apply, h t x y θ hxy, neg_zero]
theorem sub (h : SupZ R F) (h' : SupZ R G) : SupZ R (F - G) :=
  fun t x y θ hxy => by rw [coe_sub, Pi.sub_apply, h t x y θ hxy, h' t x y θ hxy, sub_zero]
theorem mul_left (h : SupZ R F) (G : SF (Pt 4) 𝕜) : SupZ R (G * F) :=
  fun t x y θ hxy => by rw [coe_mul, Pi.mul_apply, h t x y θ hxy, mul_zero]
theorem mul_right (h : SupZ R F) (G : SF (Pt 4) 𝕜) : SupZ R (F * G) :=
  fun t x y θ hxy => by rw [coe_mul, Pi.mul_apply, h t x y θ hxy, zero_mul]
theorem sum {ι : Type*} {s : Finset ι} {F : ι → SF (Pt 4) 𝕜} (h : ∀ i ∈ s, SupZ R (F i)) :
    SupZ R (∑ i ∈ s, F i) :=
  fun t x y θ hxy => by rw [SF.sum_apply]; exact Finset.sum_eq_zero fun i hi => h i hi t x y θ hxy
theorem ofReal {f : SF (Pt 4) ℝ} (h : SupZ R f) : SupZ R (SF.ofReal f : SF (Pt 4) 𝕜) :=
  fun t x y θ hxy => by rw [ofReal_apply, h t x y θ hxy, RCLike.ofReal_zero]
theorem conj (h : SupZ R F) : SupZ R (SF.conj F) :=
  fun t x y θ hxy => by rw [conj_apply, h t x y θ hxy, map_zero]
theorem rfl4 (h : SupZ R F) : SupZ R (rfl4 F) :=
  fun t x y θ hxy => by rw [rfl4_vec]; exact h _ _ _ _ (by simpa using hxy)
theorem shT (h : SupZ R F) (b : SF ℝ ℝ) : SupZ R (shT b F) :=
  fun t x y θ hxy => by rw [shT_vec]; exact h _ _ _ _ hxy
theorem kerOp3 (h : SupZ R F) (a b : ℝ) (K : SF ℝ 𝕜) : SupZ R (kerOp 3 a b K F) :=
  fun t x y θ hxy => by
    rw [kerOp3_vec]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s _ => ?_)
    rw [h _ _ _ _ hxy, mul_zero]
theorem prim0 (h : SupZ R F) (a : ℝ) : SupZ R (prim 0 a F) := fun t x y θ hxy => by
  rw [prim_apply]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s _ => ?_)
  refine h.apply ?_
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  exact hxy
theorem prim3 (h : SupZ R F) (a : ℝ) : SupZ R (prim 3 a F) := fun t x y θ hxy => by
  rw [prim_apply]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s _ => ?_)
  refine h.apply ?_
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  exact hxy
theorem av {k : ℕ} {C : Config k} (h : SupZ R F) : SupZ R (C.av F) := h.kerOp3 _ _ _
theorem In {k : ℕ} {C : Config k} (h : SupZ R F) : SupZ R (C.In F) := h.kerOp3 _ _ _

end SupZ

theorem supZ_cutz {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) : SupZ R (cutz r R) := by
  intro t x y θ hxy
  rw [cutz_vec]
  rcases hxy with h | h
  · rw [cut_eq_zero hr hrR h.le, zero_mul]
  · rw [cut_eq_zero hr hrR h.le, mul_zero]

theorem supZ_chi2 : SupZ 3 chi2 := supZ_cutz (by norm_num) (by norm_num)
theorem supZ_chi1 : SupZ 1 chi1 := supZ_cutz (by norm_num) (by norm_num)

theorem chi2_eq_one {p : Pt 4} (h1 : |p 1| ≤ 2) (h2 : |p 2| ≤ 2) : chi2 p = 1 := by
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  change |x| ≤ 2 at h1
  change |y| ≤ 2 at h2
  rw [chi2, cutz_vec, cut_eq_one (by norm_num) (by norm_num) h1,
    cut_eq_one (by norm_num) (by norm_num) h2, one_mul]

theorem chi1_eq_one {p : Pt 4} (h1 : |p 1| ≤ 1 / 2) (h2 : |p 2| ≤ 1 / 2) : chi1 p = 1 := by
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  change |x| ≤ 1 / 2 at h1
  change |y| ≤ 1 / 2 at h2
  rw [chi1, cutz_vec, cut_eq_one (by norm_num) (by norm_num) h1,
    cut_eq_one (by norm_num) (by norm_num) h2, one_mul]

end MHD
