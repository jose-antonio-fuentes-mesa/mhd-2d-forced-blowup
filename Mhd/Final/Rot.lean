/-
Section 9.6 of the paper: verification of (B3) and (B4) for the new pump.
-/
import Mhd.Final.Strain

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

namespace LayerData

variable (D : LayerData k)

/-- The new stream function, `φ + φ̃`. -/
def phiS (C : Config k) : SF3 ℝ := C.φ + SF.re (D.phif C)

theorem dxx_phiS (C : Config k) (i j : Fin 2) {t : ℝ} (ht : t ∈ J2 C) (h2 : t < C.tf - 1 / (2 * C.gr)) :
    pd (xi i) (pd (xi j) (D.phiS C)) (org t) = pd (xi i) (pd (xi j) C.φ) (org t) +
      (C.Γ * (D.Hs C i j (P0 t)).re + (pd (xi i) (pd (xi j) (D.vv C)) (org t)).re) := by
  have h : ∀ (l : Fin 3) (F : SF3 ℂ), pd l (SF.re F) = SF.re (pd l F) := fun l F => D_re _ _
  have h1 : (D.Hs C i j (P0 t)).re * C.Γ = (((C.Γ : ℝ) : ℂ) * D.Hs C i j (P0 t)).re := by
    rw [Complex.re_ofReal_mul, mul_comm]
  rw [phiS, map_add, map_add, h, h, coe_add, Pi.add_apply]
  change _ + (pd (xi i) (pd (xi j) (D.phif C)) (org t)).re = _
  rw [D.dxx_phif C i j ht h2, Complex.add_re, ← h1]; ring

theorem dtxx_phiS (C : Config k) (i j : Fin 2) {t : ℝ} (ht : t ∈ J2 C) (h2 : t < C.tf - 1 / (2 * C.gr)) :
    pd 0 (pd (xi i) (pd (xi j) (D.phiS C))) (org t) = pd 0 (pd (xi i) (pd (xi j) C.φ)) (org t) +
      (C.Γ * (pd 0 (D.Hs C i j) (P0 t)).re + (pd 0 (pd (xi i) (pd (xi j) (D.vv C))) (org t)).re) := by
  have h : ∀ (l : Fin 3) (F : SF3 ℂ), pd l (SF.re F) = SF.re (pd l F) := fun l F => D_re _ _
  have h1 : (pd 0 (D.Hs C i j) (P0 t)).re * C.Γ = (((C.Γ : ℝ) : ℂ) * pd 0 (D.Hs C i j) (P0 t)).re := by
    rw [Complex.re_ofReal_mul, mul_comm]
  rw [phiS, map_add, map_add, map_add, h, h, h, coe_add, Pi.add_apply]
  change _ + (pd 0 (pd (xi i) (pd (xi j) (D.phif C))) (org t)).re = _
  rw [D.dtxx_phif C i j ht h2, Complex.add_re, ← h1]; ring

/-- The contribution of the old pump and of the correction is very small. -/
theorem ev_small_old : ∀ᶠ C : Config k in ev k, C.Γ⁻¹ * (C.L ^ 6 + 1) ≤ (C.pw 31)⁻¹ / 4 := by
  filter_upwards [ev_LN (k := k) 7] with C h
  have hL := C.L_pos
  have h1 : C.L ^ 6 + 1 ≤ C.Λ / 4 := by
    have h2 : 1 ≤ C.L ^ 6 := one_le_pow₀ C.one_le_L
    have h3 : 2 * C.L ^ 6 ≤ C.L * C.L ^ 6 := mul_le_mul_of_nonneg_right C.hL (by positivity)
    have h4 : C.L * C.L ^ 6 = C.L ^ 7 := by ring
    linarith
  have e : C.Γ = C.pw 31 * C.pw 169 := by rw [← C.pw_add, C.pw_eq, C.Γ_eq]
  have h5 : C.Λ ≤ C.pw 169 := by
    have := C.pw_le (m := 1) (n := 169) (by norm_num)
    rwa [C.pw_eq 1, pow_one] at this
  have p1 := C.pw_pos 31
  have p2 := C.pw_pos 169
  rw [e, mul_inv]
  calc (C.pw 31)⁻¹ * (C.pw 169)⁻¹ * (C.L ^ 6 + 1) ≤ (C.pw 31)⁻¹ * (C.pw 169)⁻¹ * (C.pw 169 / 4) := by
        have : 0 < (C.pw 31)⁻¹ * (C.pw 169)⁻¹ := mul_pos (inv_pos.2 p1) (inv_pos.2 p2)
        exact mul_le_mul_of_nonneg_left (by linarith) this.le
    _ = (C.pw 31)⁻¹ / 4 := by
        have : (C.pw 169)⁻¹ * C.pw 169 = 1 := inv_mul_cancel₀ p2.ne'
        linear_combination ((C.pw 31)⁻¹ / 4) * this

/-- The strain matrix at the origin, up to very small errors. -/
theorem ev_dxx : ∀ᶠ C in ev k, ∀ t ∈ Wn C, ∀ i : Fin 2,
    |C.Γ⁻¹ * pd (xi i) (pd 2 (D.phiS C)) (org t) - (D.Hs C i 1 (P0 t)).re| ≤ (C.pw 31)⁻¹ / 4 := by
  filter_upwards [ev_bound_org (k := k) 1 2 (by decide) 0, ev_bound_org (k := k) 2 2 (by decide) 0, D.ev_vv,
    ev_Wn (k := k), ev_J1_sub (k := k), ev_small_old (k := k)] with C a1 a2 hv hW hJ hs t ht i
  obtain ⟨tJ, t2, -, -, -⟩ := hW t ht
  have tI : t ∈ C.Ia := hJ (J2_sub C tJ)
  have hΓ := C.Γ_pos
  have hL := C.L_pos
  have hA : |pd (xi i) (pd 2 C.φ) (org t)| ≤ C.L ^ 4 := by
    fin_cases i
    · exact a1 t tI
    · exact a2 t tI
  have hV : |(pd (xi i) (pd (xi 1) (D.vv C)) (org t)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hv t tJ t2 [xi i, xi 1] (by norm_num))
  have e : C.Γ⁻¹ * pd (xi i) (pd 2 (D.phiS C)) (org t) - (D.Hs C i 1 (P0 t)).re =
      C.Γ⁻¹ * (pd (xi i) (pd 2 C.φ) (org t) + (pd (xi i) (pd (xi 1) (D.vv C)) (org t)).re) := by
    have h := D.dxx_phiS C i 1 tJ t2
    change pd (xi i) (pd 2 (D.phiS C)) (org t) = pd (xi i) (pd 2 C.φ) (org t) + _ at h
    have hc : C.Γ⁻¹ * C.Γ = 1 := inv_mul_cancel₀ hΓ.ne'
    rw [h]; linear_combination (D.Hs C i 1 (P0 t)).re * hc
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hΓ)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hΓ).le) hs
  have h6 : C.L ^ 4 ≤ C.L ^ 6 := pow_le_pow_right₀ C.one_le_L (by norm_num)
  exact (abs_add_le _ _).trans (by linarith)

theorem r_pw (C : Config k) : C.r = (C.pw 28)⁻¹ := by rw [C.r_eq, C.pw_eq]

/-- (9.12): the size of the strain. -/
theorem ev_strainD : ∀ᶠ C in ev k, ∀ t ∈ Wn C, C.L⁻¹ * C.r ≤ strainD (D.phiS C) C.Γ t ∧
    strainD (D.phiS C) C.Γ t ≤ C.L * C.r := by
  have hkm := kmin_pos
  have he := Real.exp_pos (-2)
  have hc : 0 < kmin ^ 2 * Real.exp (-2) := by positivity
  filter_upwards [D.ev_dxx, D.ev_Hs11, ev_Wn (k := k), ev_const_le_L (k := k) (kmin ^ 2 * Real.exp (-2))⁻¹,
    ev_const_le_L (k := k) (2 * kmax ^ 2 + 1)] with C h1 h2 hW h3 h4 t ht
  obtain ⟨-, -, -, w1, w2⟩ := hW t ht
  have hr := C.r_pos
  obtain ⟨k1, k2⟩ := k0_mem C
  have a1 := h1 t ht 1
  have a2 := h2 t ht
  have e : strainD (D.phiS C) C.Γ t = C.Γ⁻¹ * pd (xi 1) (pd 2 (D.phiS C)) (org t) := rfl
  rw [e]
  set f := C.Γ⁻¹ * pd (xi 1) (pd 2 (D.phiS C)) (org t)
  have e31 : (C.pw 31)⁻¹ = C.r * (C.pw 3)⁻¹ := by rw [r_pw, ← mul_inv, ← C.pw_add]
  have p3 : (C.pw 3)⁻¹ ≤ C.L⁻¹ := by
    refine inv_anti₀ C.L_pos ?_
    have h5 := C.pw_le (m := 1) (n := 3) (by norm_num)
    rw [C.pw_eq 1, pow_one] at h5
    linarith [C.Λ_big, C.L_pos]
  have hLi : C.L⁻¹ ≤ kmin ^ 2 * Real.exp (-2) := inv_le_of_inv_le₀ hc h3
  have hLi1 : C.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ C.one_le_L
  have p3' := inv_pos.2 (C.pw_pos 3)
  have b := abs_le.1 (show |f - 2 * C.k0 ^ 2 * C.r * C.rhoT t| ≤ C.r * (C.pw 3)⁻¹ by
    calc |f - 2 * C.k0 ^ 2 * C.r * C.rhoT t| = |(f - (D.Hs C 1 1 (P0 t)).re) +
          ((D.Hs C 1 1 (P0 t)).re - 2 * C.k0 ^ 2 * C.r * C.rhoT t)| := by congr 1; ring
      _ ≤ (C.pw 31)⁻¹ / 4 + (C.pw 31)⁻¹ / 4 := (abs_add_le _ _).trans (add_le_add a1 a2)
      _ ≤ _ := by rw [e31]; nlinarith [mul_pos hr p3'])
  have hk0 : 0 < C.k0 := hkm.trans_le k1
  constructor
  · have m1 : kmin ^ 2 * Real.exp (-2) ≤ C.k0 ^ 2 * C.rhoT t := by gcongr
    have m2 : C.L⁻¹ ≤ 2 * C.k0 ^ 2 * C.rhoT t - (C.pw 3)⁻¹ := by linarith
    calc C.L⁻¹ * C.r ≤ (2 * C.k0 ^ 2 * C.rhoT t - (C.pw 3)⁻¹) * C.r := mul_le_mul_of_nonneg_right m2 hr.le
      _ = 2 * C.k0 ^ 2 * C.r * C.rhoT t - C.r * (C.pw 3)⁻¹ := by ring
      _ ≤ f := by linarith [b.1]
  · have hρ : C.rhoT t ≤ 1 := w2.trans (Real.exp_le_one_iff.2 (by norm_num))
    have m1 : C.k0 ^ 2 * C.rhoT t ≤ kmax ^ 2 * 1 := by
      have := (C.rhoT_pos t).le
      gcongr
    have m2 : 2 * C.k0 ^ 2 * C.rhoT t + (C.pw 3)⁻¹ ≤ C.L := by linarith
    calc f ≤ 2 * C.k0 ^ 2 * C.r * C.rhoT t + C.r * (C.pw 3)⁻¹ := by linarith [b.2]
      _ = (2 * C.k0 ^ 2 * C.rhoT t + (C.pw 3)⁻¹) * C.r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right m2 hr.le

/-- The function `ε₁`. -/
theorem ev_strainE₁ : ∀ᶠ C in ev k, ∀ t ∈ Wn C, |strainE₁ (D.phiS C) C.Γ t| ≤ (C.pw 27)⁻¹ := by
  filter_upwards [D.ev_dxx, ev_P0 (D.isO_Hs 0), ev_Wn (k := k)] with C h1 h2 hW t ht
  obtain ⟨tJ, -, -, -, -⟩ := hW t ht
  have a1 := h1 t ht 0
  have a2 := (Complex.abs_re_le_norm _).trans (h2 t tJ)
  have e6 : C.Λ ^ ((-28 : ℤ) + 1) = (C.pw 27)⁻¹ :=
    ((C.pw_inv_z 27).trans (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num))).symm
  rw [e6] at a2
  have e : strainE₁ (D.phiS C) C.Γ t = -(C.Γ⁻¹ * pd (xi 0) (pd 2 (D.phiS C)) (org t)) := rfl
  have h3 : (C.pw 31)⁻¹ ≤ (C.pw 27)⁻¹ := inv_anti₀ (C.pw_pos 27) (C.pw_le (by norm_num))
  have h4 := inv_pos.2 (C.pw_pos 27)
  rw [e, abs_neg]
  calc |C.Γ⁻¹ * pd (xi 0) (pd 2 (D.phiS C)) (org t)| = |(C.Γ⁻¹ * pd (xi 0) (pd 2 (D.phiS C)) (org t) -
        (D.Hs C 0 1 (P0 t)).re) + (D.Hs C 0 1 (P0 t)).re| := by rw [sub_add_cancel]
    _ ≤ (C.pw 31)⁻¹ / 4 + (C.pw 27)⁻¹ / 4 := (abs_add_le _ _).trans (add_le_add a1 a2)
    _ ≤ _ := by linarith

/-- The function `ε₂`: the vorticity at the origin is exactly `Γ`. -/
theorem ev_strainE₂ : ∀ᶠ C in ev k, ∀ t ∈ Wn C, |strainE₂ (D.phiS C) C.Γ t| ≤ 1 / 100 := by
  filter_upwards [D.ev_strainD, D.core_final, ev_Wn (k := k), ev_J1_sub (k := k), ev_small_old (k := k),
    ev_bound_org (k := k) 1 1 (by decide) 0, ev_bound_org (k := k) 2 2 (by decide) 0,
    ev_const_le_Λ (k := k) 400] with C h1 h2 hW hJ hs b1 b2 h400 t ht
  obtain ⟨tJ, -, -, -, -⟩ := hW t ht
  have tI : t ∈ C.Ia := hJ (J2_sub C tJ)
  have hΓ := C.Γ_pos
  have hl := inv_pos.2 C.lam_pos
  have h3 := (h2 (org t) ht (by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hl.le)
    (by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hl.le)).1
  obtain ⟨d1, d2⟩ := h1 t ht
  have c1 : |pd 1 (pd 1 C.φ) (org t)| ≤ C.L ^ 4 := b1 t tI
  have c2 : |pd 2 (pd 2 C.φ) (org t)| ≤ C.L ^ 4 := b2 t tI
  have h : ∀ (l : Fin 3) (F : SF3 ℂ), pd l (SF.re F) = SF.re (pd l F) := fun l F => D_re _ _
  have hlap : pd 1 (pd 1 (D.phiS C)) (org t) + pd 2 (pd 2 (D.phiS C)) (org t) =
      pd 1 (pd 1 C.φ) (org t) + pd 2 (pd 2 C.φ) (org t) + C.Γ := by
    have h4 := congrArg Complex.re h3
    change (pd 1 (pd 1 (D.phif C)) (org t) + pd 2 (pd 2 (D.phif C)) (org t)).re = _ at h4
    rw [Complex.add_re, Complex.ofReal_re] at h4
    rw [phiS, map_add, map_add, map_add, map_add, h, h, h, h, coe_add, coe_add, Pi.add_apply, Pi.add_apply]
    change _ + (pd 1 (pd 1 (D.phif C)) (org t)).re + (_ + (pd 2 (pd 2 (D.phif C)) (org t)).re) = _
    linarith
  have hc : C.Γ⁻¹ * C.Γ = 1 := inv_mul_cancel₀ hΓ.ne'
  have e : strainE₂ (D.phiS C) C.Γ t = C.Γ⁻¹ * (pd 1 (pd 1 C.φ) (org t) + pd 2 (pd 2 C.φ) (org t)) -
      strainD (D.phiS C) C.Γ t := by
    change C.Γ⁻¹ * pd 1 (pd 1 (D.phiS C)) (org t) - 1 = _ - C.Γ⁻¹ * pd 2 (pd 2 (D.phiS C)) (org t)
    linear_combination C.Γ⁻¹ * hlap + hc
  have hL1 := C.one_le_L
  have hr := C.r_pos
  have hd0 : 0 ≤ strainD (D.phiS C) C.Γ t := le_trans (by have := inv_pos.2 C.L_pos; positivity) d1
  have hΛ := C.Λ_pos
  -- `L r ≤ Λ⁻¹`
  have g1 : C.L * C.r ≤ C.Λ⁻¹ := by
    have h5 := C.pw_le (m := 2) (n := 28) (by norm_num)
    have h6 : C.r ≤ (C.pw 2)⁻¹ := by rw [r_pw]; exact inv_anti₀ (C.pw_pos 2) h5
    have h7 : C.L ≤ C.Λ := by linarith [C.Λ_big, C.L_pos]
    calc C.L * C.r ≤ C.Λ * (C.pw 2)⁻¹ := mul_le_mul h7 h6 hr.le hΛ.le
      _ = C.Λ⁻¹ := by rw [C.pw_eq]; field_simp
  have g2 : C.Λ⁻¹ ≤ 1 / 400 := by rw [one_div]; exact inv_anti₀ (by norm_num) h400
  have g3 : (C.pw 31)⁻¹ ≤ C.Λ⁻¹ := by
    have h5 := C.pw_le (m := 1) (n := 31) (by norm_num)
    rw [C.pw_eq 1, pow_one] at h5
    exact inv_anti₀ hΛ h5
  have g4 : |C.Γ⁻¹ * (pd 1 (pd 1 C.φ) (org t) + pd 2 (pd 2 C.φ) (org t))| ≤ 2 * ((C.pw 31)⁻¹ / 4) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hΓ)]
    have h6 : C.L ^ 4 ≤ C.L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have h7 : |pd 1 (pd 1 C.φ) (org t) + pd 2 (pd 2 C.φ) (org t)| ≤ 2 * (C.L ^ 6 + 1) :=
      (abs_add_le _ _).trans (by linarith)
    calc C.Γ⁻¹ * _ ≤ C.Γ⁻¹ * (2 * (C.L ^ 6 + 1)) := mul_le_mul_of_nonneg_left h7 (inv_pos.2 hΓ).le
      _ = 2 * (C.Γ⁻¹ * (C.L ^ 6 + 1)) := by ring
      _ ≤ _ := by linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hd0]
  linarith

/-- (9.13): the derivative of the strain. -/
theorem ev_strainD' : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ t ∈ Wn C, |deriv (strainD (D.phiS C) C.Γ) t| ≤ C.L ^ N * C.pw 157 := by
  obtain ⟨N, hN⟩ := ev_P0' (D.isO_Hs 1)
  refine ⟨N + 1, ?_⟩
  filter_upwards [hN, ev_Wn (k := k), ev_J1_sub (k := k), ev_small_old (k := k), D.ev_vv,
    ev_bound_org (k := k) 2 2 (by decide) 1] with C h1 hW hJ hs hv b1 t ht
  obtain ⟨tJ, t2, -, -, -⟩ := hW t ht
  have tI : t ∈ C.Ia := hJ (J2_sub C tJ)
  have hΓ := C.Γ_pos
  have hL := C.L_pos
  have hL1 := C.one_le_L
  have e1 : deriv (strainD (D.phiS C) C.Γ) t = C.Γ⁻¹ * pd 0 (pd 2 (pd 2 (D.phiS C))) (org t) :=
    ((hasDerivAt_orgR (pd 2 (pd 2 (D.phiS C))) t).const_mul C.Γ⁻¹).deriv
  have hA : |pd 0 (pd 2 (pd 2 C.φ)) (org t)| ≤ C.L ^ 6 := b1 t tI
  have hV : |(pd 0 (pd 2 (pd 2 (D.vv C))) (org t)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hv t tJ t2 [0, 2, 2] (by norm_num))
  have hH := (Complex.abs_re_le_norm _).trans (h1 t tJ)
  have e2 : C.pw 185 * C.L ^ N * C.Λ ^ (-28 : ℤ) = C.L ^ N * C.pw 157 := by
    have e3 : C.pw 185 = C.pw 157 * C.pw 28 := (C.pw_add 157 28).symm ▸ rfl
    have e4 : C.Λ ^ (-28 : ℤ) = (C.pw 28)⁻¹ :=
      ((C.pw_inv_z 28).trans (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num))).symm
    have h5 : C.pw 28 * (C.pw 28)⁻¹ = 1 := mul_inv_cancel₀ (C.pw_pos 28).ne'
    rw [e3, e4]; linear_combination C.pw 157 * C.L ^ N * h5
  rw [e2] at hH
  have hc : C.Γ⁻¹ * C.Γ = 1 := inv_mul_cancel₀ hΓ.ne'
  have h := D.dtxx_phiS C 1 1 tJ t2
  change pd 0 (pd 2 (pd 2 (D.phiS C))) (org t) = pd 0 (pd 2 (pd 2 C.φ)) (org t) +
    (C.Γ * (pd 0 (D.Hs C 1 1) (P0 t)).re + (pd 0 (pd 2 (pd 2 (D.vv C))) (org t)).re) at h
  have e5 : C.Γ⁻¹ * pd 0 (pd 2 (pd 2 (D.phiS C))) (org t) = (pd 0 (D.Hs C 1 1) (P0 t)).re +
      C.Γ⁻¹ * (pd 0 (pd 2 (pd 2 C.φ)) (org t) + (pd 0 (pd 2 (pd 2 (D.vv C))) (org t)).re) := by
    rw [h]; linear_combination (pd 0 (D.Hs C 1 1) (P0 t)).re * hc
  have h7 : |C.Γ⁻¹ * (pd 0 (pd 2 (pd 2 C.φ)) (org t) + (pd 0 (pd 2 (pd 2 (D.vv C))) (org t)).re)| ≤ (C.pw 31)⁻¹ / 4 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hΓ)]
    exact le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hV)) (inv_pos.2 hΓ).le) hs
  have h8 : (C.pw 31)⁻¹ / 4 ≤ C.L ^ N * C.pw 157 := by
    have h9 : (C.pw 31)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (C.one_le_pw 31)
    have h10 : 1 ≤ C.L ^ N * C.pw 157 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (C.one_le_pw 157)
    linarith
  rw [e1, e5]
  refine (abs_add_le _ _).trans ((add_le_add hH (h7.trans h8)).trans ?_)
  have h11 : 0 ≤ C.L ^ N * C.pw 157 := mul_nonneg (by positivity) (C.pw_pos 157).le
  calc C.L ^ N * C.pw 157 + C.L ^ N * C.pw 157 = 2 * (C.L ^ N * C.pw 157) := by ring
    _ ≤ C.L * (C.L ^ N * C.pw 157) := mul_le_mul_of_nonneg_right C.hL h11
    _ = _ := by rw [pow_succ]; ring

end LayerData

end MHD
