/-
Section 5.5 of the paper: the external field and the equations of the layer (Lemma 5.5).
-/
import Mhd.Phase.StreamOp

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- `F` vanishes near the points with `|z₁|, |z₂| < r`. -/
def VanIn (r : ℝ) (F : Prof) : Prop := ∀ p : Pt 4, |p 1| < r → |p 2| < r → ⇑F =ᶠ[𝓝 p] ⇑(0 : Prof)

theorem VanIn.pd {r : ℝ} {F : Prof} (h : VanIn r F) (i : Fin 4) : VanIn r (pd i F) := fun p h1 h2 => by
  have := D_congr_of_eventuallyEq (h p h1 h2) (Pi.single i 1)
  rwa [map_zero] at this

theorem VanIn.apply {r : ℝ} {F : Prof} (h : VanIn r F) {p : Pt 4} (h1 : |p 1| < r) (h2 : |p 2| < r) :
    F p = 0 := (h p h1 h2).eq_of_nhds

theorem VanIn.add {r : ℝ} {F K : Prof} (h : VanIn r F) (h' : VanIn r K) : VanIn r (F + K) :=
  fun p h1 h2 => by
    filter_upwards [h p h1 h2, h' p h1 h2] with q e1 e2
    rw [coe_add, Pi.add_apply, e1, e2]; exact add_zero _

theorem VanIn.mul_left {r : ℝ} {F : Prof} (h : VanIn r F) (K : Prof) : VanIn r (K * F) :=
  fun p h1 h2 => by
    filter_upwards [h p h1 h2] with q e1
    rw [coe_mul, Pi.mul_apply, e1]; exact mul_zero _

/-- Products of functions with disjoint supports. -/
theorem SupZ.mul_van {R r : ℝ} {F K : Prof} (h : SupZ R F) (h' : VanIn r K) (hr : R < r) :
    F * K = 0 := by
  ext p
  by_cases hp : R < |p 1| ∨ R < |p 2|
  · rw [coe_mul, Pi.mul_apply, h.apply hp, zero_mul]; rfl
  · rw [not_or, not_lt, not_lt] at hp
    rw [coe_mul, Pi.mul_apply, h'.apply (hp.1.trans_lt hr) (hp.2.trans_lt hr), mul_zero]; rfl

namespace Config

variable (C : Config k)

theorem _root_.MHD.VanIn.dd {r : ℝ} {F : Prof} (h : VanIn r F) (c : Fin 2) : VanIn r (C.dd c F) := by
  rw [dd_eq]; exact ((h.pd 3).mul_left _).add ((h.pd _).mul_left _)

theorem brk_van {R r : ℝ} {F K : Prof} (h : SupZ R F) (h' : VanIn r K) (hr : R < r) : C.brk F K = 0 := by
  rw [brk_eq, (h.dd 0).mul_van (h'.dd C 1) hr, (h.dd 1).mul_van (h'.dd C 0) hr, sub_zero]

/-- The external potential `A_ext = -Γ⁻¹ν σ(t) z₂ χ₂(z)`. -/
def Aext (σ : SF ℝ ℝ) : Prof := -(const (((C.Γ⁻¹ * C.ν : ℝ) : ℂ)) * rc (lift 0 σ) * rc (X 2 * chi2))

/-- The function `σ(t)` as a profile. -/
abbrev sgp (σ : SF ℝ ℝ) : Prof := rc (lift 0 σ)

theorem slow_Aext (σ : SF ℝ ℝ) : Slow (C.Aext σ) := by
  refine Slow.neg (Slow.mul (Slow.mul (Slow.const _) (Slow.rc (slow_lift σ))) (Slow.rc ?_))
  exact Slow.mul (pd_X_ne (by decide)) (slow_cutz 2 3)

variable {C} {σ : SF ℝ ℝ}

/-- Where `χ₂ = 1`, the external potential is `-Γ⁻¹ν σ(t) z₂`. -/
theorem Aext_eq {p : Pt 4} (h1 : |p 1| < 2) (h2 : |p 2| < 2) :
    ⇑(C.Aext σ) =ᶠ[𝓝 p] ⇑(-(const (((C.Γ⁻¹ * C.ν : ℝ) : ℂ)) * sgp σ * rc (X 2)) : Prof) := by
  have ho : IsOpen {q : Pt 4 | |q 1| < 2 ∧ |q 2| < 2} :=
    (isOpen_lt (continuous_apply 1).abs continuous_const).inter
      (isOpen_lt (continuous_apply 2).abs continuous_const)
  filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with q hq
  change -(_ * _ * (((q 2 * chi2 q : ℝ) : ℂ))) = -(_ * _ * ((q 2 : ℝ) : ℂ))
  rw [chi2_eq_one hq.1.le hq.2.le, mul_one]

/-- `Γ⁻¹Γ = 1`. -/
theorem Γ_mul_inv : (const ((C.Γ : ℝ) : ℂ) : Prof) * const ((C.Γ⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← map_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ C.Γ_pos.ne', Complex.ofReal_one, map_one]

/-- The derivatives `d_a` of the external potential where `χ₂ = 1`. -/
theorem dd_Aext_van :
    VanIn 2 (C.dd 0 (C.Aext σ)) ∧ VanIn 2 (C.dd 1 (C.Aext σ) + const ((C.Γ⁻¹ : ℝ) : ℂ) * sgp σ) := by
  set B : Prof := -(const (((C.Γ⁻¹ * C.ν : ℝ) : ℂ)) * sgp σ * rc (X 2)) with hB
  have hσ : ∀ i : Fin 4, i ≠ 0 → pd i (sgp σ) = 0 := fun i hi => by
    rw [pd_ofReal, pd_lift_ne (Ne.symm hi), map_zero]
  have hX : ∀ i : Fin 4, (2 : Fin 4) ≠ i → pd i (rc (X 2)) = 0 := fun i hi => by
    rw [pd_ofReal, pd_X_ne hi, map_zero]
  have h2 : pd 2 (rc (X 2)) = 1 := by rw [pd_ofReal, pd_X_self, map_one]
  have hBs : Slow B := by
    rw [Slow, hB, map_neg, pd_mul, pd_mul, pd_const, hσ 3 (by decide), hX 3 (by decide)]; ring
  have e0 : C.dd 0 B = 0 := by
    rw [dd_slow hBs]
    change _ * pd 1 B = 0
    rw [hB, map_neg, pd_mul, pd_mul, pd_const, hσ 1 (by decide), hX 1 (by decide)]; ring
  have e1 : C.dd 1 B = -(const ((C.Γ⁻¹ : ℝ) : ℂ) * sgp σ) := by
    rw [dd_slow hBs]
    change _ * pd 2 B = _
    have := ν_mul_inv4 (C := C)
    rw [hB, map_neg, pd_mul, pd_mul, pd_const, hσ 2 (by decide), h2, Complex.ofReal_mul, map_mul]
    linear_combination -(const ((C.Γ⁻¹ : ℝ) : ℂ) * sgp σ) * this
  have key : ∀ (c : Fin 2) {p : Pt 4}, |p 1| < 2 → |p 2| < 2 →
      ⇑(C.dd c (C.Aext σ)) =ᶠ[𝓝 p] ⇑(C.dd c B) := by
    intro c p h1 h2
    have h := Aext_eq (C := C) (σ := σ) h1 h2
    have a1 := D_congr_of_eventuallyEq h (Pi.single 3 1)
    have a2 := D_congr_of_eventuallyEq h (Pi.single (zi c) 1)
    filter_upwards [a1, a2] with q q1 q2
    have q1' : pd 3 (C.Aext σ) q = pd 3 B q := q1
    have q2' : pd (zi c) (C.Aext σ) q = pd (zi c) B q := q2
    simp only [dd_eq, coe_add, coe_mul, Pi.add_apply, Pi.mul_apply, q1', q2']
  refine ⟨fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩
  · have := key 0 h1 h2
    rwa [e0] at this
  · filter_upwards [key 1 h1 h2] with q hq
    rw [coe_add, Pi.add_apply, hq, e1]
    exact neg_add_cancel _

/-- **(5.14), first part:** `Γ [F, A_ext] = -σ d₁F` if `F` is supported in `|z₁|, |z₂| ≤ 1`. -/
theorem brk_Aext {F : Prof} (h : SupZ 1 F) :
    const ((C.Γ : ℝ) : ℂ) * C.brk F (C.Aext σ) = -(sgp σ * C.dd 0 F) := by
  obtain ⟨h0, h1⟩ := dd_Aext_van (C := C) (σ := σ)
  have e0 := (h.dd (C := C) 1).mul_van h0 (by norm_num)
  have e1 := (h.dd (C := C) 0).mul_van h1 (by norm_num)
  have := Γ_mul_inv (C := C)
  rw [brk_eq]
  linear_combination (-const ((C.Γ : ℝ) : ℂ)) * e0 + const ((C.Γ : ℝ) : ℂ) * e1 -
    sgp σ * C.dd 0 F * this

/-- **(5.14), second part:** `𝓛 A_ext = 0` if `|z₁|, |z₂| < 2`. -/
theorem lp_Aext_van : VanIn 2 (C.lp (C.Aext σ)) := by
  obtain ⟨h0, h1⟩ := dd_Aext_van (C := C) (σ := σ)
  set c : Prof := const ((C.Γ⁻¹ : ℝ) : ℂ) * sgp σ with hc
  have hcs : ∀ a : Fin 2, C.dd a c = 0 := by
    intro a
    have hs : Slow c := (Slow.const _).mul (Slow.rc (slow_lift σ))
    rw [dd_slow hs, hc, pd_mul, pd_const, pd_ofReal, pd_lift_ne (Ne.symm (zi_ne_zero a)), map_zero]
    ring
  have h2 : ∀ a : Fin 2, VanIn 2 (C.dd a (C.dd 1 (C.Aext σ))) := by
    intro a
    have := h1.dd C a
    rwa [map_add, hcs, add_zero] at this
  rw [lp_eq]
  exact (((h0.dd C 0).mul_left _).add ((h2 0).mul_left _)).add ((h2 1).mul_left _)

theorem lp_neg (F : Prof) : C.lp (-F) = -C.lp F := by simp only [lp_eq, map_neg]; ring

/-! ### The residuals -/

variable (C σ)

/-- The residual `R_A` of (5.15). -/
def RA (A Z : Prof) : Prof :=
  C.tr A + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo Z) A - sgp σ * C.dd 0 (C.NS Z)

/-- The residual `R_Z` of (5.16). -/
def RZ (A Z : Prof) : Prof :=
  C.tr Z + const ((C.Γ : ℝ) : ℂ) * (C.brk (C.Bo Z) Z - C.brk A (C.lp A)) - sgp σ * C.dd 0 (C.lp A)

/-- The slow terms of Lemma 5.5. -/
def sG (Z : Prof) : Prof :=
  C.tr (C.Aext σ) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Sl (C.nav Z)) (C.Aext σ)

def sF (Z : Prof) : Prof :=
  C.tr (C.Es Z) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Sl (C.nav Z)) (C.Es Z) -
    const ((C.Γ : ℝ) : ℂ) * C.brk (C.Aext σ) (C.lp (C.Aext σ))

variable {C σ}

/-- **Lemma 5.5**, first formula. -/
theorem residual_G {A Z : Prof} (hZ : SupZ 1 Z) :
    C.tr (A + C.Aext σ) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo Z) (A + C.Aext σ) =
      C.RA σ A Z + C.sG σ Z := by
  have h := brk_Aext (C := C) (σ := σ) (hZ.NS (C := C))
  rw [map_add, brk_add_right, RA, sG]
  have e : C.brk (C.Bo Z) (C.Aext σ) = C.brk (C.NS Z) (C.Aext σ) +
      C.brk (C.Sl (C.nav Z)) (C.Aext σ) := by rw [Bo, brk_add_left]
  rw [e]
  linear_combination h

/-- **Lemma 5.5**, second formula. -/
theorem residual_F {A Z : Prof} (hP : PerT C.P Z) (hZ : SupZ 1 Z) (hA : SupZ 1 A) :
    C.tr (C.lp (C.Bo Z)) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo Z) (C.lp (C.Bo Z)) -
        const ((C.Γ : ℝ) : ℂ) * C.brk (A + C.Aext σ) (C.lp (A + C.Aext σ)) =
      C.RZ σ A Z + (C.tr (C.Ef Z) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo Z) (C.Ef Z)) + C.sF σ Z := by
  have h := brk_Aext (C := C) (σ := σ) (hA.lp (C := C))
  have h1 : C.brk A (C.lp (C.Aext σ)) = 0 := C.brk_van hA lp_Aext_van (by norm_num)
  have h2 : C.brk (C.NS Z) (C.Es Z) = 0 :=
    C.brk_van hZ.NS (fun p h1 h2 => Es_eq_zero hP hZ h1 h2) (by norm_num)
  have e : C.brk (C.Bo Z) (C.Es Z) = C.brk (C.Sl (C.nav Z)) (C.Es Z) := by
    conv_lhs => rw [Bo, brk_add_left, h2, zero_add]
  have e3 : C.brk (C.Aext σ) (C.lp A) = -C.brk (C.lp A) (C.Aext σ) := C.brk_anti _ _
  rw [lp_Bo hP, map_add, map_add, brk_add_right, brk_add_right, e, lp_add, brk_add_left, brk_add_right,
    brk_add_right, h1, e3, RZ, sF]
  linear_combination h

end Config

end MHD
