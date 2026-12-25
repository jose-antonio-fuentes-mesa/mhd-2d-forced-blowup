/-
Lemma 2.1 of the paper: if `u = ∇^⊥φ`, `B = ∇^⊥ψ`, then `(u, B)` solves the MHD system with the forces
`f = ∇^⊥Δ⁻¹F[φ,ψ]` and `g = ∇^⊥G[φ,ψ]`.  The pressure is given explicitly, as a line integral of a field
with zero curl and zero mean.  Everything is done at a fixed time `t`.
-/
import Mhd.Defs
import Mhd.Cascade.Periodic

open Set Real
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### Fields given by functions in `SF3` -/

/-- The scalar field `(t, x) ↦ a(t, x)`. -/
def scal (a : SF3 ℝ) : ℝ → ℝ × ℝ → ℝ := fun t x => a ![t, x.1, x.2]

/-- The vector field with components `a` and `b`. -/
def vec (a b : SF3 ℝ) : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => (a ![t, x.1, x.2], b ![t, x.1, x.2])

/-- The field `∇^⊥φ = (-∂₂φ, ∂₁φ)`. -/
def perp (φ : SF3 ℝ) : ℝ → ℝ × ℝ → ℝ × ℝ := vec (-SF.pd 2 φ) (SF.pd 1 φ)

theorem pd₁_scal (a : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) : pd₁ (scal a t) x = SF.pd 1 a ![t, x.1, x.2] :=
  (hasDerivAt_pd1 a t x.1 x.2).deriv

theorem pd₂_scal (a : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) : pd₂ (scal a t) x = SF.pd 2 a ![t, x.1, x.2] :=
  (hasDerivAt_pd2 a t x.1 x.2).deriv

theorem divg_vec (a b : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) :
    divg (vec a b t) x = SF.pd 1 a ![t, x.1, x.2] + SF.pd 2 b ![t, x.1, x.2] := by
  rw [divg, ← pd₁_scal, ← pd₂_scal]; rfl

theorem curl_vec (a b : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) :
    curl (vec a b t) x = SF.pd 1 b ![t, x.1, x.2] - SF.pd 2 a ![t, x.1, x.2] := by
  rw [curl, ← pd₁_scal, ← pd₂_scal]; rfl

theorem grad_scal (a : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) :
    grad (scal a t) x = (SF.pd 1 a ![t, x.1, x.2], SF.pd 2 a ![t, x.1, x.2]) := by
  rw [grad, pd₁_scal, pd₂_scal]

theorem adv_vec (a b c d : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) :
    adv (vec a b t) (vec c d t) x =
      ((a * SF.pd 1 c + b * SF.pd 2 c) ![t, x.1, x.2],
        (a * SF.pd 1 d + b * SF.pd 2 d) ![t, x.1, x.2]) := by
  have e1 : (fun y => (vec c d t y).1) = scal c t := rfl
  have e2 : (fun y => (vec c d t y).2) = scal d t := rfl
  rw [adv, e1, e2, pd₁_scal, pd₂_scal, pd₁_scal, pd₂_scal]
  rfl

theorem hasDerivAt_vec (a b : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun s => vec a b s x) (vec (SF.pd 0 a) (SF.pd 0 b) t x) t :=
  (hasDerivAt_pd0 a t x.1 x.2).prodMk (hasDerivAt_pd0 b t x.1 x.2)

theorem contDiff_vec (a b : SF3 ℝ) : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => vec a b q.1 q.2) :=
  (a.contDiff.comp contDiff_vec3).prodMk (b.contDiff.comp contDiff_vec3)

theorem contDiff_scal (a : SF3 ℝ) : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => scal a q.1 q.2) :=
  a.contDiff.comp contDiff_vec3

theorem periodic2_vec {a b : SF3 ℝ} (ha : IsPer a) (hb : IsPer b) (t : ℝ) : Periodic2 (vec a b t) :=
  fun x y => ⟨by simp [vec, ha.p1, hb.p1], by simp [vec, ha.p2, hb.p2]⟩

theorem divg_perp (φ : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) : divg (perp φ t) x = 0 := by
  rw [perp, divg_vec, map_neg, pd_comm 1 2 φ]
  simp

theorem curl_perp (φ : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) : curl (perp φ t) x = lap φ ![t, x.1, x.2] := by
  rw [perp, curl_vec, map_neg, lap]
  simp

theorem periodic2_perp {φ : SF3 ℝ} (h : IsPer φ) (t : ℝ) : Periodic2 (perp φ t) :=
  periodic2_vec (h.pd 2).neg (h.pd 1) t

theorem zeroMean_vec {a b : SF3 ℝ} {t : ℝ} (ha : cellInt a t = 0) (hb : cellInt b t = 0) :
    ZeroMean (vec a b t) := ⟨ha, hb⟩

theorem zeroMean_perp {φ : SF3 ℝ} (h : IsPer φ) (t : ℝ) : ZeroMean (perp φ t) :=
  zeroMean_vec (by rw [cellInt_neg, cellInt_pd2 h, neg_zero]) (cellInt_pd1 h t)

/-! ### The pressure -/

/-- The first component of `∂ₜu + u·∇u - B·∇B - f`, where `u, B, f` are the perpendicular gradients of
`φ, ψ, ϕ`. -/
def resid₁ (φ ψ ϕ : SF3 ℝ) : SF3 ℝ :=
  SF.pd 0 (-SF.pd 2 φ) +
    (-SF.pd 2 φ * SF.pd 1 (-SF.pd 2 φ) + SF.pd 1 φ * SF.pd 2 (-SF.pd 2 φ)) -
    (-SF.pd 2 ψ * SF.pd 1 (-SF.pd 2 ψ) + SF.pd 1 ψ * SF.pd 2 (-SF.pd 2 ψ)) - (-SF.pd 2 ϕ)

/-- The second component of the same field. -/
def resid₂ (φ ψ ϕ : SF3 ℝ) : SF3 ℝ :=
  SF.pd 0 (SF.pd 1 φ) +
    (-SF.pd 2 φ * SF.pd 1 (SF.pd 1 φ) + SF.pd 1 φ * SF.pd 2 (SF.pd 1 φ)) -
    (-SF.pd 2 ψ * SF.pd 1 (SF.pd 1 ψ) + SF.pd 1 ψ * SF.pd 2 (SF.pd 1 ψ)) - SF.pd 1 ϕ

theorem curl_resid (φ ψ ϕ : SF3 ℝ) :
    SF.pd 1 (resid₂ φ ψ ϕ) - SF.pd 2 (resid₁ φ ψ ϕ) = FF φ ψ - lap ϕ := by
  simp only [resid₁, resid₂, FF, lap, br, map_add, map_sub, map_neg, pd_mul]
  simp only [pd_comm 1 0, pd_comm 2 0, pd_comm 2 1]
  ring

theorem resid₁_div (φ ψ ϕ : SF3 ℝ) : resid₁ φ ψ ϕ =
    SF.pd 1 (SF.pd 2 φ * SF.pd 2 φ - SF.pd 2 ψ * SF.pd 2 ψ) +
      SF.pd 2 (-SF.pd 0 φ - SF.pd 1 φ * SF.pd 2 φ + SF.pd 1 ψ * SF.pd 2 ψ + ϕ) := by
  simp only [resid₁, map_add, map_sub, map_neg, pd_mul]
  simp only [pd_comm 2 0, pd_comm 2 1]
  ring

theorem resid₂_div (φ ψ ϕ : SF3 ℝ) : resid₂ φ ψ ϕ =
    SF.pd 1 (SF.pd 0 φ - SF.pd 1 φ * SF.pd 2 φ + SF.pd 1 ψ * SF.pd 2 ψ - ϕ) +
      SF.pd 2 (SF.pd 1 φ * SF.pd 1 φ - SF.pd 1 ψ * SF.pd 1 ψ) := by
  simp only [resid₂, map_add, map_sub, pd_mul]
  simp only [pd_comm 1 0, pd_comm 2 1]
  ring

theorem isPer_resid₁ {φ ψ ϕ : SF3 ℝ} (h1 : IsPer φ) (h2 : IsPer ψ) (h3 : IsPer ϕ) :
    IsPer (resid₁ φ ψ ϕ) :=
  ((((h1.pd 2).neg.pd 0).add (((h1.pd 2).neg.mul ((h1.pd 2).neg.pd 1)).add
    ((h1.pd 1).mul ((h1.pd 2).neg.pd 2)))).sub (((h2.pd 2).neg.mul ((h2.pd 2).neg.pd 1)).add
    ((h2.pd 1).mul ((h2.pd 2).neg.pd 2)))).sub (h3.pd 2).neg

theorem isPer_resid₂ {φ ψ ϕ : SF3 ℝ} (h1 : IsPer φ) (h2 : IsPer ψ) (h3 : IsPer ϕ) :
    IsPer (resid₂ φ ψ ϕ) :=
  ((((h1.pd 1).pd 0).add (((h1.pd 2).neg.mul ((h1.pd 1).pd 1)).add
    ((h1.pd 1).mul ((h1.pd 1).pd 2)))).sub (((h2.pd 2).neg.mul ((h2.pd 1).pd 1)).add
    ((h2.pd 1).mul ((h2.pd 1).pd 2)))).sub (h3.pd 1)

theorem cellInt_resid₁ {φ ψ ϕ : SF3 ℝ} (h1 : IsPer φ) (h2 : IsPer ψ) (h3 : IsPer ϕ) (t : ℝ) :
    cellInt (resid₁ φ ψ ϕ) t = 0 := by
  rw [resid₁_div, cellInt_add, cellInt_pd1, cellInt_pd2, add_zero]
  · exact (((h1.pd 0).neg.sub ((h1.pd 1).mul (h1.pd 2))).add ((h2.pd 1).mul (h2.pd 2))).add h3
  · exact ((h1.pd 2).mul (h1.pd 2)).sub ((h2.pd 2).mul (h2.pd 2))

theorem cellInt_resid₂ {φ ψ ϕ : SF3 ℝ} (h1 : IsPer φ) (h2 : IsPer ψ) (h3 : IsPer ϕ) (t : ℝ) :
    cellInt (resid₂ φ ψ ϕ) t = 0 := by
  rw [resid₂_div, cellInt_add, cellInt_pd1, cellInt_pd2, add_zero]
  · exact ((h1.pd 1).mul (h1.pd 1)).sub ((h2.pd 1).mul (h2.pd 1))
  · exact (((h1.pd 0).sub ((h1.pd 1).mul (h1.pd 2))).add ((h2.pd 1).mul (h2.pd 2))).sub h3

/-- The restriction to `x₂ = 0`, as a function that does not depend on `x₂`. -/
def onAxis (a : SF3 ℝ) : SF3 ℝ := subst ![X 0, X 1, 0] a

theorem onAxis_apply (a : SF3 ℝ) (t x y : ℝ) : onAxis a ![t, x, y] = a ![t, x, 0] := by
  rw [onAxis, subst_apply]
  congr 1
  ext i; fin_cases i <;> simp

/-- The potential of a field `(R₁, R₂)` with zero curl:
`P(t, x) = ∫₀^{x₁} R₁(t, s, 0) ds + ∫₀^{x₂} R₂(t, x₁, s) ds`. -/
def potential (R₁ R₂ : SF3 ℝ) : SF3 ℝ := prim 1 0 (onAxis R₁) + prim 2 0 R₂

theorem potential_apply (R₁ R₂ : SF3 ℝ) (t x y : ℝ) : potential R₁ R₂ ![t, x, y] =
    (∫ s in (0 : ℝ)..x, R₁ ![t, s, 0]) + ∫ s in (0 : ℝ)..y, R₂ ![t, x, s] := by
  rw [potential, coe_add, Pi.add_apply, prim_apply, prim_apply]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ => ?_
    have : Function.update (![t, x, y] : Pt 3) 1 s = ![t, s, y] := by
      ext i; fin_cases i <;> simp [Function.update]
    simp only [this, onAxis_apply]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    have : Function.update (![t, x, y] : Pt 3) 2 s = ![t, x, s] := by
      ext i; fin_cases i <;> simp [Function.update]
    simp only [this]

theorem pd2_potential (R₁ R₂ : SF3 ℝ) : SF.pd 2 (potential R₁ R₂) = R₂ := by
  rw [potential, map_add, pd_prim_self, pd_prim_ne (by decide)]
  have h : SF.pd 2 (onAxis R₁) = 0 := by
    rw [onAxis, pd_subst, Fin.sum_univ_three]
    simp [pd_X]
  rw [h]
  have : prim 1 0 (0 : SF3 ℝ) = 0 := by ext p; simp [prim_apply]
  rw [this, zero_add]

theorem cont1 (a : SF3 ℝ) (t y : ℝ) : Continuous fun s : ℝ => a ![t, s, y] :=
  a.continuous.comp (continuous_vec3.comp
    (by fun_prop : Continuous fun s : ℝ => ((t, s, y) : ℝ × ℝ × ℝ)))

theorem cont2 (a : SF3 ℝ) (t x : ℝ) : Continuous fun s : ℝ => a ![t, x, s] :=
  a.continuous.comp (continuous_vec3.comp
    (by fun_prop : Continuous fun s : ℝ => ((t, x, s) : ℝ × ℝ × ℝ)))

/-- `∂₁P = R₁` at the times when the curl of the field vanishes. -/
theorem pd1_potential {R₁ R₂ : SF3 ℝ} {t : ℝ}
    (h : ∀ x y : ℝ, SF.pd 1 R₂ ![t, x, y] = SF.pd 2 R₁ ![t, x, y]) (x y : ℝ) :
    SF.pd 1 (potential R₁ R₂) ![t, x, y] = R₁ ![t, x, y] := by
  rw [potential, map_add, pd_prim_self, pd_prim_ne (by decide), coe_add, Pi.add_apply, onAxis_apply,
    prim_apply]
  have e : ∀ s : ℝ, Function.update (![t, x, y] : Pt 3) 2 s = ![t, x, s] := by
    intro s; ext i; fin_cases i <;> simp [Function.update]
  simp only [e, h]
  rw [show (![t, x, y] : Pt 3) 2 = y from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => R₁ ![t, x, s])
      (fun s _ => hasDerivAt_pd2 R₁ t x s) ((cont2 _ t x).intervalIntegrable _ _)]
  ring

/-- The integral of `R₂` over a period in `x₂` vanishes. -/
theorem integral_R₂ {R₁ R₂ : SF3 ℝ} {t : ℝ} (h1 : IsPer R₁)
    (h : ∀ x y : ℝ, SF.pd 1 R₂ ![t, x, y] = SF.pd 2 R₁ ![t, x, y]) (hm : cellInt R₂ t = 0)
    (x : ℝ) : ∫ s in (0 : ℝ)..(2 * π), R₂ ![t, x, s] = 0 := by
  have hp := Real.pi_pos
  set I : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..(2 * π), R₂ ![t, x, s] with hI
  have hd : ∀ x, HasDerivAt I 0 x := by
    intro x
    have h2 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := fun x s => R₂ ![t, x, s]) (x₀ := x) (u := Set.univ) Filter.univ_mem (a := 0) (b := 2 * π)
      (((R₂.contDiff.comp (contDiff_vec3.comp (contDiff_const.prodMk contDiff_id))).of_le
        (by simp)).contDiffOn)
    have h3 := h2.hasDerivAt
    refine h3.congr_deriv ?_
    have hint : IntervalIntegrable (fun s => fderiv ℝ (fun x => R₂ ![t, x, s]) x)
        MeasureTheory.volume 0 (2 * π) := by
      have : (fun s => fderiv ℝ (fun x => R₂ ![t, x, s]) x) =
          fun s => ContinuousLinearMap.toSpanSingleton ℝ (SF.pd 1 R₂ ![t, x, s]) := by
        funext s
        exact (hasDerivAt_pd1 R₂ t x s).hasFDerivAt.fderiv
      rw [this]
      exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
        (cont2 _ t x)).intervalIntegrable _ _
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    have : ∀ s, (fderiv ℝ (fun x => R₂ ![t, x, s]) x) 1 = SF.pd 2 R₁ ![t, x, s] := by
      intro s
      rw [fderiv_apply_one_eq_deriv, (hasDerivAt_pd1 R₂ t x s).deriv, h]
    simp only [this]
    exact integral_pd2_eq_zero h1 t x
  have hconst : ∀ x y, I x = I y :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) fun x => (hd x).deriv
  have h4 : cellInt R₂ t = 2 * π * I x := by
    rw [cellInt]
    change ∫ y in (0 : ℝ)..(2 * π), I y = _
    simp only [hconst _ x]
    simp
  rw [hm] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left (by positivity)

/-- The integral of `R₁` over a period in `x₁` vanishes. -/
theorem integral_R₁ {R₁ R₂ : SF3 ℝ} {t : ℝ} (h2 : IsPer R₂)
    (h : ∀ x y : ℝ, SF.pd 1 R₂ ![t, x, y] = SF.pd 2 R₁ ![t, x, y]) (hm : cellInt R₁ t = 0)
    (y : ℝ) : ∫ s in (0 : ℝ)..(2 * π), R₁ ![t, s, y] = 0 := by
  have hp := Real.pi_pos
  set I : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..(2 * π), R₁ ![t, s, y] with hI
  have hd : ∀ y, HasDerivAt I 0 y := by
    intro y
    have h2' := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := fun y s => R₁ ![t, s, y]) (x₀ := y) (u := Set.univ) Filter.univ_mem (a := 0) (b := 2 * π)
      (((R₁.contDiff.comp (contDiff_vec3.comp
        (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)))).of_le (by simp)).contDiffOn)
    have h3 := h2'.hasDerivAt
    refine h3.congr_deriv ?_
    have hint : IntervalIntegrable (fun s => fderiv ℝ (fun y => R₁ ![t, s, y]) y)
        MeasureTheory.volume 0 (2 * π) := by
      have : (fun s => fderiv ℝ (fun y => R₁ ![t, s, y]) y) =
          fun s => ContinuousLinearMap.toSpanSingleton ℝ (SF.pd 2 R₁ ![t, s, y]) := by
        funext s
        exact (hasDerivAt_pd2 R₁ t s y).hasFDerivAt.fderiv
      rw [this]
      exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
        (cont1 _ t y)).intervalIntegrable _ _
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    have : ∀ s, (fderiv ℝ (fun y => R₁ ![t, s, y]) y) 1 = SF.pd 1 R₂ ![t, s, y] := by
      intro s
      rw [fderiv_apply_one_eq_deriv, (hasDerivAt_pd2 R₁ t s y).deriv, h]
    simp only [this]
    exact integral_pd1_eq_zero h2 t y
  have hconst : ∀ x y, I x = I y :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) fun x => (hd x).deriv
  have h4 : cellInt R₁ t = 2 * π * I y := by
    rw [cellInt_swap]
    change ∫ y in (0 : ℝ)..(2 * π), I y = _
    simp only [hconst _ y]
    simp
  rw [hm] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left (by positivity)

/-- The potential is periodic at the times when the field has zero curl and zero mean. -/
theorem periodic2_potential {R₁ R₂ : SF3 ℝ} {t : ℝ} (h1 : IsPer R₁) (h2 : IsPer R₂)
    (h : ∀ x y : ℝ, SF.pd 1 R₂ ![t, x, y] = SF.pd 2 R₁ ![t, x, y])
    (hm1 : cellInt R₁ t = 0) (hm2 : cellInt R₂ t = 0) : Periodic2 (scal (potential R₁ R₂) t) := by
  intro x y
  have ii1 : ∀ a b c : ℝ, IntervalIntegrable (fun s => R₁ ![t, s, c]) MeasureTheory.volume a b :=
    fun a b c => (cont1 R₁ t c).intervalIntegrable _ _
  have ii2 : ∀ a b c : ℝ, IntervalIntegrable (fun s => R₂ ![t, c, s]) MeasureTheory.volume a b :=
    fun a b c => (cont2 R₂ t c).intervalIntegrable _ _
  constructor
  · change potential R₁ R₂ ![t, x + 2 * π, y] = potential R₁ R₂ ![t, x, y]
    rw [potential_apply, potential_apply]
    simp only [h2.p1]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii1 0 x 0) (ii1 x (x + 2 * π) 0)]
    have hper : Function.Periodic (fun s => R₁ ![t, s, 0]) (2 * π) := fun s => h1.p1 t s 0
    have := hper.intervalIntegral_add_eq x 0
    rw [zero_add] at this
    rw [this, integral_R₁ h2 h hm1, add_zero]
  · change potential R₁ R₂ ![t, x, y + 2 * π] = potential R₁ R₂ ![t, x, y]
    rw [potential_apply, potential_apply]
    congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii2 0 y x) (ii2 y (y + 2 * π) x)]
    have hper : Function.Periodic (fun s => R₂ ![t, x, s]) (2 * π) := fun s => h2.p2 t x s
    have := hper.intervalIntegral_add_eq y 0
    rw [zero_add] at this
    rw [this, integral_R₂ h1 h hm2, add_zero]

end MHD
