/-
Section 6.2 of the paper: the propagator of one pulse of the model problem (6.5).
-/
import Mhd.Stage1.Weights

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem rc_add (f g : SF (Pt 4) ℝ) : rc (f + g) = rc f + rc g := map_add _ _ _
theorem rc_sub (f g : SF (Pt 4) ℝ) : rc (f - g) = rc f - rc g := map_sub _ _ _
theorem rc_mul (f g : SF (Pt 4) ℝ) : rc (f * g) = rc f * rc g := map_mul _ _ _
theorem rc_neg (f : SF (Pt 4) ℝ) : rc (-f) = -rc f := map_neg _ _
theorem rc_const (c : ℝ) : rc (const c) = const (c : ℂ) := rfl

/-- The first component of the propagator of one pulse. -/
def upA (κ : ℝ) (b : SF ℝ ℝ) (X : Prof × Prof) : Prof :=
  const (1 / 2) * (shT b X.1 + shT (-b) X.1) + const ((κ⁻¹ : ℝ) / 2 : ℂ) * (shT b X.2 - shT (-b) X.2)

/-- The second component of the propagator of one pulse. -/
def upH (κ : ℝ) (b : SF ℝ ℝ) (X : Prof × Prof) : Prof :=
  const ((κ : ℝ) / 2 : ℂ) * (shT b X.1 - shT (-b) X.1) + const (1 / 2) * (shT b X.2 + shT (-b) X.2)

/-- The propagator of one pulse: `A ± κ⁻¹H` is translated by `±b(t)`. -/
def Uop (κ : ℝ) (b : SF ℝ ℝ) (X : Prof × Prof) : Prof × Prof := (upA κ b X, upH κ b X)

theorem Uop_add (κ : ℝ) (b : SF ℝ ℝ) (X Y : Prof × Prof) : Uop κ b (X + Y) = Uop κ b X + Uop κ b Y := by
  refine Prod.ext ?_ ?_
  · change upA κ b (X + Y) = upA κ b X + upA κ b Y
    simp only [upA, Prod.fst_add, Prod.snd_add, map_add]; ring
  · change upH κ b (X + Y) = upH κ b X + upH κ b Y
    simp only [upH, Prod.fst_add, Prod.snd_add, map_add]; ring

theorem const_half_mul {κ : ℝ} (hκ : κ ≠ 0) :
    (const ((κ⁻¹ : ℝ) / 2 : ℂ) * const ((κ : ℝ) / 2 : ℂ) : Prof) = const (1 / 4) := by
  rw [← map_mul]
  congr 1
  have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  push_cast; field_simp; norm_num

theorem Uop_neg_right {κ : ℝ} (hκ : κ ≠ 0) (b : SF ℝ ℝ) (X : Prof × Prof) :
    Uop κ b (Uop κ (-b) X) = X := by
  have h := const_half_mul hκ
  have h2 : (const (1 / 2) * const (1 / 2) : Prof) = const (1 / 4) := by
    rw [← map_mul]; norm_num
  have h4 : (4 : Prof) * const (1 / 4) = 1 := by
    have e : (4 : Prof) = const 4 := (map_ofNat const 4).symm
    rw [e, ← map_mul, ← map_one const]; norm_num
  have e1 : ∀ F : Prof, shT b (shT (-b) F) = F := fun F => by rw [shT_shT, add_neg_cancel, shT_zero]
  have e2 : ∀ F : Prof, shT (-b) (shT b F) = F := fun F => by rw [shT_shT, neg_add_cancel, shT_zero]
  have ec : ∀ (b : SF ℝ ℝ) (c : ℂ), shT b (const c : Prof) = const c := fun _ _ => rfl
  refine Prod.ext ?_ ?_
  · change upA κ b (upA κ (-b) X, upH κ (-b) X) = X.1
    simp only [upA, upH, neg_neg, map_add, map_mul, map_sub, ec, e1, e2]
    generalize shT b (shT b X.1) = a1
    generalize shT (-b) (shT (-b) X.1) = a2
    generalize shT b (shT b X.2) = a3
    generalize shT (-b) (shT (-b) X.2) = a4
    linear_combination (2 * X.1 + a1 + a2) * h2 + (2 * X.1 - a1 - a2) * h + X.1 * h4
  · change upH κ b (upA κ (-b) X, upH κ (-b) X) = X.2
    simp only [upA, upH, neg_neg, map_add, map_mul, map_sub, ec, e1, e2]
    generalize shT b (shT b X.1) = a1
    generalize shT (-b) (shT (-b) X.1) = a2
    generalize shT b (shT b X.2) = a3
    generalize shT (-b) (shT (-b) X.2) = a4
    linear_combination (2 * X.2 + a3 + a4) * h2 + (2 * X.2 - a3 - a4) * h + X.2 * h4

/-- The derivative in time of the propagator. -/
theorem pd0_upA {κ : ℝ} (hκ : κ ≠ 0) (b : SF ℝ ℝ) (X : Prof × Prof) : pd 0 (upA κ b X) =
    upA κ b (pd 0 X.1, pd 0 X.2) + rc (lift 0 (d1 b)) * (const ((κ⁻¹ : ℝ) : ℂ) * pd 3 (upH κ b X)) := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have h : (const ((κ⁻¹ : ℝ) : ℂ) * const ((κ : ℝ) / 2 : ℂ) : Prof) = const (1 / 2) := by
    rw [← map_mul]
    congr 1
    have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    push_cast; field_simp
  have h' : (const ((κ⁻¹ : ℝ) : ℂ) * const (1 / 2) : Prof) = const ((κ⁻¹ : ℝ) / 2 : ℂ) := by
    rw [← map_mul]; congr 1; ring
  simp only [upA, upH, pd_mul, pd_const, map_add, map_sub, pd0_shT, pd_shT_ne _ _ h3, map_neg]
  linear_combination -(rc (lift 0 (d1 b)) * (shT b (pd 3 X.1) - shT (-b) (pd 3 X.1))) * h -
    rc (lift 0 (d1 b)) * (shT b (pd 3 X.2) + shT (-b) (pd 3 X.2)) * h'

theorem pd0_upH (κ : ℝ) (b : SF ℝ ℝ) (X : Prof × Prof) (hκ : κ ≠ 0) : pd 0 (upH κ b X) =
    upH κ b (pd 0 X.1, pd 0 X.2) + rc (lift 0 (d1 b)) * (const ((κ : ℝ) : ℂ) * pd 3 (upA κ b X)) := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have h : (const ((κ : ℝ) : ℂ) * const ((κ⁻¹ : ℝ) / 2 : ℂ) : Prof) = const (1 / 2) := by
    rw [← map_mul]
    congr 1
    have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    push_cast; field_simp
  have h' : (const ((κ : ℝ) : ℂ) * const (1 / 2) : Prof) = const ((κ : ℝ) / 2 : ℂ) := by
    rw [← map_mul]; congr 1; ring
  simp only [upA, upH, pd_mul, pd_const, map_add, map_sub, pd0_shT, pd_shT_ne _ _ h3, map_neg]
  linear_combination -(rc (lift 0 (d1 b)) * (shT b (pd 3 X.2) - shT (-b) (pd 3 X.2))) * h -
    rc (lift 0 (d1 b)) * (shT b (pd 3 X.1) + shT (-b) (pd 3 X.1)) * h'

end MHD
