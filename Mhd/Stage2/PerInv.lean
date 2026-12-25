/-
The inverse of `∂_θ² - a²` on `P`-periodic functions, Section 8.2 of the paper, and its action on
weights that decay away from the points of `Pℤ`.
-/
import Mhd.Stage2.Fam

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-- The kernel `-cosh(a(P/2 - s)) / (2a sinh(aP/2))`. -/
def KpR (a : ℝ) : SF ℝ ℝ :=
  ⟨fun s => -(Real.cosh (a * (C.P / 2 - s)) / (2 * a * Real.sinh (a * (C.P / 2)))), by
    have h : ContDiff ℝ ∞ (fun s : ℝ => a * (C.P / 2 - s)) := by fun_prop
    exact ((Real.contDiff_cosh.comp h).div_const _).neg⟩

theorem KpR_apply (a s : ℝ) :
    C.KpR a s = -(Real.cosh (a * (C.P / 2 - s)) / (2 * a * Real.sinh (a * (C.P / 2)))) := rfl

/-- The derivative of the kernel. -/
def KpR' (a : ℝ) : SF ℝ ℝ :=
  ⟨fun s => Real.sinh (a * (C.P / 2 - s)) / (2 * Real.sinh (a * (C.P / 2))), by
    have h : ContDiff ℝ ∞ (fun s : ℝ => a * (C.P / 2 - s)) := by fun_prop
    exact (Real.contDiff_sinh.comp h).div_const _⟩

theorem sinh_pos' {a : ℝ} (ha : 0 < a) : 0 < Real.sinh (a * (C.P / 2)) :=
  Real.sinh_pos_iff.2 (by have := C.P_pos; positivity)

theorem d1_KpR {a : ℝ} (ha : 0 < a) : d1 (C.KpR a) = C.KpR' a := by
  ext s
  rw [d1_apply]
  have h1 : HasDerivAt (fun s : ℝ => a * (C.P / 2 - s)) (a * -1) s :=
    ((hasDerivAt_id' s).const_sub (C.P / 2)).const_mul a
  have h2 := ((h1.cosh).div_const (2 * a * Real.sinh (a * (C.P / 2)))).neg
  refine h2.deriv.trans ?_
  have := (C.sinh_pos' ha).ne'
  change _ = Real.sinh (a * (C.P / 2 - s)) / (2 * Real.sinh (a * (C.P / 2)))
  field_simp

theorem d1_KpR' {a : ℝ} (ha : 0 < a) : d1 (C.KpR' a) = const (a ^ 2) * C.KpR a := by
  ext s
  rw [d1_apply]
  have h1 : HasDerivAt (fun s : ℝ => a * (C.P / 2 - s)) (a * -1) s :=
    ((hasDerivAt_id' s).const_sub (C.P / 2)).const_mul a
  have h2 := (h1.sinh).div_const (2 * Real.sinh (a * (C.P / 2)))
  refine h2.deriv.trans ?_
  have := (C.sinh_pos' ha).ne'
  change _ = a ^ 2 * -(Real.cosh (a * (C.P / 2 - s)) / (2 * a * Real.sinh (a * (C.P / 2))))
  field_simp

/-- **The inverse of `∂_θ² - a²`** on periodic functions. -/
def Dp (a : ℝ) (F : Prof) : Prof := kerOp 3 0 C.P (SF.ofReal (C.KpR a)) F

variable {C}

theorem _root_.MHD.PerT.Dp {P a : ℝ} {F : Prof} (h : PerT P F) : PerT P (C.Dp a F) := h.kerOp _ _ _
theorem _root_.MHD.SupZ.Dp {R a : ℝ} {F : Prof} (h : SupZ R F) : SupZ R (C.Dp a F) := h.kerOp3 _ _ _
theorem pd_Dp (a : ℝ) (i : Fin 4) (F : Prof) : pd i (C.Dp a F) = C.Dp a (pd i F) := pd_kerOp _ _ _ _ _ _
theorem Dp_add (a : ℝ) (F G : Prof) : C.Dp a (F + G) = C.Dp a F + C.Dp a G := kerOp_add _ _ _ _ _ _
theorem Dp_neg (a : ℝ) (F : Prof) : C.Dp a (-F) = -C.Dp a F := kerOp_neg _ _ _ _ _
theorem Dp_sub (a : ℝ) (F G : Prof) : C.Dp a (F - G) = C.Dp a F - C.Dp a G := kerOp_sub _ _ _ _ _ _
theorem Dp_const_mul (a : ℝ) (c : ℂ) (F : Prof) : C.Dp a (const c * F) = const c * C.Dp a F :=
  kerOp_const_mul _ _ _ _ _ _
theorem Dp_zero (a : ℝ) : C.Dp a 0 = 0 := by have := Dp_sub (C := C) a 0 0; simpa using this
theorem Dp_slow_mul (a : ℝ) {f : Prof} (hf : Slow f) (F : Prof) : C.Dp a (f * F) = f * C.Dp a F :=
  kerOp3_slow_mul hf _ _ _ _

theorem Dp_conj (a : ℝ) (F : Prof) : C.Dp a (SF.conj F) = SF.conj (C.Dp a F) := by
  rw [Dp, Dp, conj_kerOp, conj_ofReal]

theorem Dp_rfl4 (a : ℝ) {F : Prof} (h : PerT C.P F) : C.Dp a (rfl4 F) = rfl4 (C.Dp a F) := by
  refine kerOp3_rfl4 h fun s => ?_
  change ((C.KpR a s : ℝ) : ℂ) = ((C.KpR a (C.P - s) : ℝ) : ℂ)
  rw [KpR_apply, KpR_apply]
  congr 3
  rw [← Real.cosh_neg]; congr 1; ring

/-- `(∂_θ² - a²) 𝖣_a F = F` and `𝖣_a (∂_θ² - a²) F = F` for periodic functions. -/
theorem Dp_pd3_pd3 {a : ℝ} (ha : 0 < a) {F : Prof} (h : PerT C.P F) :
    C.Dp a (pd 3 (pd 3 F)) = F + const ((a ^ 2 : ℝ) : ℂ) * C.Dp a F := by
  have hs := C.sinh_pos' ha
  have hP := C.P_pos
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have hdK : d1 (SF.ofReal (C.KpR a) : SF ℝ ℂ) = SF.ofReal (C.KpR' a) := by
    rw [d1_ofReal, d1_KpR C ha]
  have hdK' : d1 (SF.ofReal (C.KpR' a) : SF ℝ ℂ) = const ((a ^ 2 : ℝ) : ℂ) * SF.ofReal (C.KpR a) := by
    rw [d1_ofReal, d1_KpR' C ha, map_mul]; rfl
  have e1 : (SF.ofReal (C.KpR a) : SF ℝ ℂ) C.P = (SF.ofReal (C.KpR a) : SF ℝ ℂ) 0 := by
    change ((C.KpR a C.P : ℝ) : ℂ) = ((C.KpR a 0 : ℝ) : ℂ)
    rw [KpR_apply, KpR_apply]
    congr 3
    rw [← Real.cosh_neg]; congr 1; ring
  have e2 : (SF.ofReal (C.KpR' a) : SF ℝ ℂ) C.P = -(1 / 2) := by
    change ((Real.sinh (a * (C.P / 2 - C.P)) / (2 * Real.sinh (a * (C.P / 2))) : ℝ) : ℂ) = _
    have : a * (C.P / 2 - C.P) = -(a * (C.P / 2)) := by ring
    rw [this, Real.sinh_neg]
    have h3 : -Real.sinh (a * (C.P / 2)) / (2 * Real.sinh (a * (C.P / 2))) = -(1 / 2) := by field_simp
    rw [h3]; push_cast; ring
  have e3 : (SF.ofReal (C.KpR' a) : SF ℝ ℂ) 0 = 1 / 2 := by
    change ((Real.sinh (a * (C.P / 2 - 0)) / (2 * Real.sinh (a * (C.P / 2))) : ℝ) : ℂ) = _
    rw [sub_zero]
    have h3 : Real.sinh (a * (C.P / 2)) / (2 * Real.sinh (a * (C.P / 2))) = 1 / 2 := by field_simp
    rw [h3]; push_cast; ring
  have p1 := perT_iff'.1 (h.pd 3) t x y θ
  have p2 := perT_iff'.1 h t x y θ
  have k1 := kerOp3_pd3 0 C.P (SF.ofReal (C.KpR a)) (pd 3 F) ![t, x, y, θ]
  have k2 := kerOp3_pd3 0 C.P (SF.ofReal (C.KpR' a)) F ![t, x, y, θ]
  change C.Dp a (pd 3 (pd 3 F)) _ = _ * pd 3 F ![t, x, y, θ + C.P] - _ * pd 3 F ![t, x, y, θ + 0] - _ at k1
  change _ = _ * F ![t, x, y, θ + C.P] - _ * F ![t, x, y, θ + 0] - _ at k2
  rw [hdK, e1, p1, add_zero, sub_self, zero_sub, k2, hdK', e2, e3, p2, add_zero] at k1
  have k3 : kerOp 3 0 C.P (const ((a ^ 2 : ℝ) : ℂ) * SF.ofReal (C.KpR a)) F ![t, x, y, θ] =
      ((a ^ 2 : ℝ) : ℂ) * C.Dp a F ![t, x, y, θ] := by
    rw [Dp, kerOp3_vec, kerOp3_vec, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    change (((a ^ 2 : ℝ) : ℂ) * _) * _ = _
    ring
  rw [k3] at k1
  rw [k1]
  change _ = F _ + ((a ^ 2 : ℝ) : ℂ) * C.Dp a F _
  ring

theorem pd3_pd3_Dp {a : ℝ} (ha : 0 < a) {F : Prof} (h : PerT C.P F) :
    pd 3 (pd 3 (C.Dp a F)) = F + const ((a ^ 2 : ℝ) : ℂ) * C.Dp a F := by
  rw [pd_Dp, pd_Dp, Dp_pd3_pd3 ha h]

/-! ### The size of the kernel -/

/-- `|K(s)| ≤ C e^{-a min(s, P-s)}`, in the form that we need. -/
theorem KpR_bound {a c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hP : 1 ≤ c * C.P) {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ C.P) :
    |C.KpR a s| ≤ 2 / c * Real.exp (-(c * min s (C.P - s))) := by
  have ha0 : 0 < a := hc.trans_le ha
  have hP0 := C.P_pos
  set m := min s (C.P - s) with hm
  have hm0 : 0 ≤ m := le_min h0 (by linarith)
  have hsh := C.sinh_pos' ha0
  -- the numerator
  have h1 : Real.cosh (a * (C.P / 2 - s)) ≤ Real.exp (a * (C.P / 2) - a * m) := by
    have h2 : |a * (C.P / 2 - s)| = a * (C.P / 2) - a * m := by
      rw [abs_mul, abs_of_pos ha0, ← mul_sub]
      congr 1
      rcases le_total s (C.P - s) with h | h
      · rw [hm, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [hm, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    rw [← h2, ← Real.cosh_abs, Real.cosh_eq]
    have h3 : Real.exp (-|a * (C.P / 2 - s)|) ≤ Real.exp |a * (C.P / 2 - s)| :=
      Real.exp_le_exp.2 (by linarith [abs_nonneg (a * (C.P / 2 - s))])
    linarith
  -- the denominator
  have h3 : Real.exp (a * (C.P / 2)) / 4 ≤ Real.sinh (a * (C.P / 2)) := by
    rw [Real.sinh_eq]
    have h4 : Real.exp (-(a * (C.P / 2))) ≤ Real.exp (a * (C.P / 2)) / 2 := by
      have h5 : Real.exp (-(a * (C.P / 2))) = Real.exp (a * (C.P / 2)) * Real.exp (-(a * C.P)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : Real.exp (-(a * C.P)) ≤ 1 / 2 := by
        have h7 : 1 ≤ a * C.P := hP.trans (by gcongr)
        have h8 : Real.exp (-(a * C.P)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        have h9 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          refine inv_anti₀ (by norm_num) ?_
          have := Real.add_one_le_exp (1 : ℝ); linarith
        exact h8.trans h9
      rw [h5]
      have := Real.exp_pos (a * (C.P / 2))
      nlinarith
    linarith
  have hE := Real.exp_pos (a * (C.P / 2))
  rw [KpR_apply, abs_neg, abs_div, abs_of_pos (Real.cosh_pos _), abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  have h10 : Real.exp (a * (C.P / 2) - a * m) ≤ Real.exp (a * (C.P / 2)) * Real.exp (-(c * m)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : c * m ≤ a * m := by gcongr
    linarith
  have hE2 := Real.exp_pos (-(c * m))
  calc _ ≤ Real.exp (a * (C.P / 2)) * Real.exp (-(c * m)) := h1.trans h10
    _ = 2 / c * Real.exp (-(c * m)) * (2 * c * (Real.exp (a * (C.P / 2)) / 4)) := by field_simp; norm_num
    _ ≤ _ := by gcongr

end Config

/-! ### Weights that decay away from `Pℤ` -/

/-- The exponent `c₁` of the decay. -/
def c1 : ℝ := kmin
theorem c1_pos : 0 < c1 := kmin_pos

/-- The weight `e^{-c₁ dist(θ, Pℤ)}`. -/
def wd : Weight k 4 := fun C p => Real.exp (-(c1 * |redT C.P (p 3)|))

theorem wd_pos (C : Config k) (p : Pt 4) : 0 < wd C p := Real.exp_pos _
theorem wd_le_one (C : Config k) (p : Pt 4) : wd C p ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := mul_nonneg c1_pos.le (abs_nonneg (redT C.P (p 3))); linarith)

theorem wle_wd_one {𝓕 : Frame k 4} : WLe 𝓕 (wd : Weight k 4) one1 :=
  .of_le (Eventually.of_forall fun C p _ => wd_le_one C p)

section Classes

variable {s : ℕ} {J : Config k → Set ℝ} {b : ℤ} {F : Fam k 4 ℂ} {a : Config k → ℝ}

theorem ev_cP : ∀ᶠ C in ev k, 1 ≤ c1 * C.P := by
  filter_upwards [ev_const_le_L (k := k) c1⁻¹] with C hC
  have h := c1_pos
  rw [C.P_eq]
  have h2 : c1 * c1⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  have h3 : c1 * c1⁻¹ ≤ c1 * C.L := by gcongr
  nlinarith [C.L_pos]

theorem ev_Dp_const : ∀ᶠ C in ev k, C.P * (2 / c1) ≤ C.L ^ 2 := by
  filter_upwards [ev_const_le_L (k := k) (16 / c1)] with C hC
  have h := c1_pos
  have hL := C.L_pos
  calc C.P * (2 / c1) = 16 / c1 * C.L := by rw [C.P_eq]; ring
    _ ≤ C.L * C.L := by gcongr
    _ = _ := by ring

/-- The operator `𝖣_a` is `O(1)` for weights that do not depend on `θ`. -/
theorem IsO.Dp {ς : Weight k 4} (h : IsO (fr4 J s) F (Wt b ς)) (hς : ThInd ς) (ha : ∀ C, c1 ≤ a C) :
    IsO (fr4 J s) (fun C => C.Dp (a C) (F C)) (Wt b ς) := by
  refine h.kerTh hς ⟨2, ?_⟩
  filter_upwards [ev_cP, ev_Dp_const] with C h1 h2 s hs
  have h3 := C.KpR_bound c1_pos (ha C) h1 hs.1.le hs.2
  change C.P * ‖((C.KpR (a C) s : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h4 : Real.exp (-(c1 * min s (C.P - s))) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have := mul_nonneg c1_pos.le (le_min hs.1.le (by linarith [hs.2] : 0 ≤ C.P - s))
    linarith
  have hP := C.P_pos
  have h5 : 0 < 2 / c1 := div_pos two_pos c1_pos
  calc _ ≤ C.P * (2 / c1 * 1) := by gcongr; exact h3.trans (by gcongr)
    _ ≤ _ := by rw [mul_one]; exact h2

/-- **The operator `𝖣_a` is `O(1)` for the weight `e^{-c₁ dist(θ, Pℤ)}`.** -/
theorem IsO.Dp_wd (h : IsO (fr4 J s) F (Wt b wd)) (ha : ∀ C, c1 ≤ a C) :
    IsO (fr4 J s) (fun C => C.Dp (a C) (F C)) (Wt b wd) := by
  refine h.kerOp (Eventually.of_forall fun C p hp x => fr4_shift hp x) h.nonneg ⟨2, ?_⟩
  filter_upwards [ev_cP, ev_Dp_const] with C h1 h2 p _ s hs
  rw [uIoc_of_le C.P_pos.le] at hs
  have hP := C.P_pos
  have h3 := C.KpR_bound c1_pos (ha C) h1 hs.1.le hs.2
  change |C.P - 0| * ‖((C.KpR (a C) s : ℝ) : ℂ)‖ * _ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, sub_zero, abs_of_pos hP, Wt, Wt]
  set m := min s (C.P - s) with hm
  -- the triangle inequality for the distances
  have e : (p + s • Pi.single 3 (1 : ℝ) : Pt 4) 3 = p 3 + s := by simp
  have h4 : |redT C.P (p 3)| ≤ |redT C.P (p 3 + s)| + m := by
    set n := round ((p 3 + s) / C.P) with hn
    have e2 : redT C.P (p 3 + s) = p 3 + s - C.P * n := rfl
    rcases le_total s (C.P - s) with h | h
    · have h5 := abs_redT_le_abs hP (p 3) n
      have h6 : p 3 - C.P * n = redT C.P (p 3 + s) - s := by rw [e2]; ring
      rw [hm, min_eq_left h]
      calc _ ≤ |redT C.P (p 3 + s) - s| := by rw [← h6]; exact h5
        _ ≤ _ := (abs_sub _ _).trans (by rw [abs_of_pos hs.1])
    · have h5 := abs_redT_le_abs hP (p 3) (n - 1)
      have h6 : p 3 - C.P * ((n - 1 : ℤ) : ℝ) = redT C.P (p 3 + s) + (C.P - s) := by
        rw [e2]; push_cast; ring
      rw [hm, min_eq_right h]
      calc _ ≤ |redT C.P (p 3 + s) + (C.P - s)| := by rw [← h6]; exact h5
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith [hs.2] : 0 ≤ C.P - s)])
  have hz := Λz_pos C b
  have h7 : Real.exp (-(c1 * m)) * wd C (p + s • Pi.single 3 (1 : ℝ)) ≤ wd C p := by
    rw [wd, wd, ← Real.exp_add, e]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h4 c1_pos.le
    linarith
  have h5 : 0 < 2 / c1 := div_pos two_pos c1_pos
  have hw := wd_pos C (p + s • Pi.single 3 (1 : ℝ))
  calc C.P * |C.KpR (a C) s| * (C.Λ ^ b * wd C (p + s • Pi.single 3 (1 : ℝ)))
      ≤ C.P * (2 / c1 * Real.exp (-(c1 * m))) * (C.Λ ^ b * wd C (p + s • Pi.single 3 (1 : ℝ))) := by gcongr
    _ = C.P * (2 / c1) * (C.Λ ^ b * (Real.exp (-(c1 * m)) * wd C (p + s • Pi.single 3 (1 : ℝ)))) := by ring
    _ ≤ C.L ^ 2 * (C.Λ ^ b * wd C p) := by
        have := Real.exp_pos (-(c1 * m))
        gcongr

end Classes

end MHD
