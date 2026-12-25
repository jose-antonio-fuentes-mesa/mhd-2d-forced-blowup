/-
Section 9.3 and 9.6 of the paper: the vorticity in the new core.
-/
import Mhd.Final.PropA

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### Geometry of the new core -/

theorem isO_psii_sub (i j : Fin 2) :
    IsO F2 (fun C : Config k => C.psii i j - const (if i = j then 1 else 0)) (Wt (-149) one1) :=
  isO_sub_frz ((isO_psii (s := 1) i j).mono_J ev_J1_sub le_rfl) fun C => by
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [frz_vec, ← C.lift_psiiT]
    change C.psiiT i j C.tB = if i = j then 1 else 0
    fin_cases i <;> fin_cases j
    · exact C.Ψ_tB 1 1
    · change -C.Ψ 0 1 C.tB = 0; rw [C.Ψ_tB 0 1]; simp
    · change -C.Ψ 1 0 C.tB = 0; rw [C.Ψ_tB 1 0]; simp
    · exact C.Ψ_tB 0 0

/-- Eventually, small functions are smaller than any constant. -/
theorem ev_small {F : Fam k 4 ℝ} (h : IsO F2 F (Wt (-149) one1)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ C in ev k, ∀ p : Pt 4, p 0 ∈ J2 C → |p 1| < 4 → |p 2| < 4 → |F C p| ≤ c := by
  obtain ⟨N, hN⟩ := h []
  filter_upwards [hN, ev_LN (k := k) N, ev_const_le_Λ (k := k) c⁻¹] with C h1 h2 h3 p ht hx hy
  have h4 := h1 p ⟨ht, hx, hy⟩
  rw [wcost_nil, one_mul, Wt_one] at h4
  have hΛ := C.Λ_pos
  have hL := pow_pos C.L_pos N
  have h5 : C.Λ ^ (-149 : ℤ) ≤ C.Λ ^ (-2 : ℤ) := Λz_le C (by norm_num)
  have h6 : C.Λ ^ (-2 : ℤ) = C.Λ⁻¹ * C.Λ⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hΛ.ne']; norm_num
  have h7 : C.Λ⁻¹ ≤ c := inv_le_of_inv_le₀ hc h3
  have h8 : 0 < C.Λ⁻¹ := inv_pos.2 hΛ
  calc |F C p| = ‖F C p‖ := rfl
    _ ≤ C.L ^ N * C.Λ ^ (-149 : ℤ) := h4
    _ ≤ (C.Λ / 4) * (C.Λ⁻¹ * C.Λ⁻¹) := by
        rw [← h6]
        exact mul_le_mul h2 h5 (Λz_pos C _).le (by positivity)
    _ = C.Λ⁻¹ / 4 := by field_simp
    _ ≤ c := by linarith

/-- The phase vanishes at `x = 0`. -/
theorem YY_zero (C : Config k) (a : Fin 2) (t : ℝ) : C.YY a ![t, 0, 0, 0] = 0 := by
  have h := C.YY_refl a ![t, 0, 0, 0]
  have e : Config.refl4 ![t, 0, 0, 0] = ![t, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [Config.refl4]
  rw [e] at h; linarith

/-- `Λ λ⁻¹ = ν⁻¹`. -/
theorem lam_inv (C : Config k) : C.Λ * C.lam⁻¹ = C.ν⁻¹ := by
  have h1 := C.Λν
  have h2 := C.ν_pos
  have h3 := C.lam_pos
  have h4 := C.Λ_pos
  field_simp
  linarith

theorem Λ_le_ν (C : Config k) : C.Λ ≤ C.ν := by
  have h1 := C.Λν
  have h2 : C.lam = C.Λ ^ qq k := C.lam_eq
  have h3 : C.Λ ^ 2 ≤ C.Λ ^ qq k := pow_le_pow_right₀ C.one_le_Λ (by have := qq_ge k; omega)
  have h4 := C.Λ_pos
  nlinarith

theorem abs_psiiT_le (C : Config k) (a j : Fin 2) (t : ℝ) : |C.psiiT a j t| ≤ C.L := by
  fin_cases a <;> fin_cases j
  · exact C.lin.bound t 1 1
  · change |-C.Ψ 0 1 t| ≤ _; rw [abs_neg]; exact C.lin.bound t 0 1
  · change |-C.Ψ 1 0 t| ≤ _; rw [abs_neg]; exact C.lin.bound t 1 0
  · exact C.lin.bound t 0 0

/-- The new core. -/
def Rc (C : Config k) : Set (Pt 3) := {p | p 0 ∈ J2 C ∧ |p 1| < 7 / 4 * C.lam⁻¹ ∧ |p 2| < 7 / 4 * C.lam⁻¹}

theorem isOpen_Rc (C : Config k) : IsOpen (Rc C) := by
  have o0 : IsOpen {q : Pt 3 | q 0 ∈ J2 C} := isOpen_Ioo.preimage (continuous_apply 0)
  have o1 : IsOpen {q : Pt 3 | |q 1| < 7 / 4 * C.lam⁻¹} := isOpen_lt (continuous_apply 1).abs continuous_const
  have o2 : IsOpen {q : Pt 3 | |q 2| < 7 / 4 * C.lam⁻¹} := isOpen_lt (continuous_apply 2).abs continuous_const
  exact o0.inter (o1.inter o2)

theorem gz_small {C : Config k} {p : Pt 3} (h1 : |p 1| < 7 / 4 * C.lam⁻¹) (h2 : |p 2| < 7 / 4 * C.lam⁻¹) (a : Fin 2) :
    |C.gz a p| < 1 / 2 := by
  have hL := C.L_pos
  have hΛ := C.Λ_pos
  have b := fun j => abs_psiiT_le C a j (p 0)
  have hl := inv_pos.2 C.lam_pos
  have e : C.gz a p = C.Λ * (C.psiiT a 0 (p 0) * p 1 + C.psiiT a 1 (p 0) * p 2) := rfl
  rw [e, abs_mul, abs_of_pos hΛ]
  have h3 : |C.psiiT a 0 (p 0) * p 1 + C.psiiT a 1 (p 0) * p 2| ≤ C.L * (7 / 4 * C.lam⁻¹) + C.L * (7 / 4 * C.lam⁻¹) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (b 0) h1.le (abs_nonneg _) hL.le
    · rw [abs_mul]; exact mul_le_mul (b 1) h2.le (abs_nonneg _) hL.le
  have h4 : C.ν⁻¹ ≤ (8 * C.L)⁻¹ := inv_anti₀ (by positivity) (C.Λ_big.trans (Λ_le_ν C))
  have h5 : C.L * (8 * C.L)⁻¹ = 1 / 8 := by field_simp
  calc C.Λ * _ ≤ C.Λ * (C.L * (7 / 4 * C.lam⁻¹) + C.L * (7 / 4 * C.lam⁻¹)) := by gcongr
    _ = 7 / 2 * (C.L * (C.Λ * C.lam⁻¹)) := by ring
    _ ≤ 7 / 2 * (C.L * (8 * C.L)⁻¹) := by rw [lam_inv]; gcongr
    _ < 1 / 2 := by rw [h5]; norm_num

/-- In the new core `|z₁|, |z₂| < 1/2` and `|θ| < 2`. -/
theorem core_geom : ∀ᶠ C : Config k in ev k, ∀ p ∈ Rc C, |C.gz 0 p| < 1 / 2 ∧ |C.gz 1 p| < 1 / 2 ∧ |C.gsh 3 p| < 2 := by
  have c0 : (0 : ℝ) < 1 / 100 := by norm_num
  filter_upwards [ev_small (isO_ya_sub2 (k := k) 0) c0, ev_small (isO_ya_sub2 (k := k) 1) c0,
    ev_small (isO_psii_sub (k := k) 0 0) c0, ev_small (isO_psii_sub (k := k) 0 1) c0,
    ev_small (isO_psii_sub (k := k) 1 0) c0, ev_small (isO_psii_sub (k := k) 1 1) c0] with C y0 y1 p00 p01 p10 p11 p hp
  obtain ⟨ht, h1, h2⟩ := hp
  refine ⟨gz_small h1 h2 0, gz_small h1 h2 1, ?_⟩
  set q : ℝ → Pt 3 := fun s => ![p 0, s * p 1, s * p 2] with hq
  have hl := inv_pos.2 C.lam_pos
  have q1 : ∀ s : ℝ, HasDerivAt q (![0, p 1, p 2] : Pt 3) s := fun s => by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const s (p 0)
    · have h := (hasDerivAt_id' s).mul_const (p 1)
      rw [one_mul] at h; exact h
    · have h := (hasDerivAt_id' s).mul_const (p 2)
      rw [one_mul] at h; exact h
  have q2 : ∀ s : ℝ, HasDerivAt (fun s => C.gsh 3 (q s)) (p 1 * pd 1 (C.gsh 3) (q s) + p 2 * pd 2 (C.gsh 3) (q s)) s := fun s => by
    have h3 := ((C.gsh 3).differentiableAt (q s)).hasFDerivAt.comp_hasDerivAt s (q1 s)
    have e : (![0, p 1, p 2] : Pt 3) = p 1 • (Pi.single 1 1 : Pt 3) + p 2 • (Pi.single 2 1 : Pt 3) := by
      ext i; fin_cases i <;> simp
    have e2 : fderiv ℝ (⇑(C.gsh 3)) (q s) (![0, p 1, p 2] : Pt 3) =
        p 1 * pd 1 (C.gsh 3) (q s) + p 2 * pd 2 (C.gsh 3) (q s) := by
      rw [e, map_add, map_smul, map_smul]; rfl
    rw [← e2]; exact h3
  have bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖p 1 * pd 1 (C.gsh 3) (q s) + p 2 * pd 2 (C.gsh 3) (q s)‖ ≤ 19 / 10 := by
    intro s hs
    have s1 : |q s 1| < 7 / 4 * C.lam⁻¹ := by
      change |s * p 1| < _
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt h1
    have s2 : |q s 2| < 7 / 4 * C.lam⁻¹ := by
      change |s * p 2| < _
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt h2
    set P : Pt 4 := fun i => C.gsh i (q s) with hP
    have P0 : P 0 ∈ J2 C := ht
    have P1 : |P 1| < 4 := (gz_small s1 s2 0).trans (by norm_num)
    have P2 : |P 2| < 4 := (gz_small s1 s2 1).trans (by norm_num)
    have a0 := y0 P P0 P1 P2
    have a1 := y1 P P0 P1 P2
    have b00 := p00 P P0 P1 P2
    have b01 := p01 P P0 P1 P2
    have b10 := p10 P P0 P1 P2
    have b11 := p11 P P0 P1 P2
    rw [← C.lift_psiiT] at b00 b01 b10 b11
    change |C.ya 0 P - 1| ≤ _ at a0
    change |C.ya 1 P - 0| ≤ _ at a1
    change |C.psiiT 0 0 (p 0) - 1| ≤ _ at b00
    change |C.psiiT 0 1 (p 0) - 0| ≤ _ at b01
    change |C.psiiT 1 0 (p 0) - 0| ≤ _ at b10
    change |C.psiiT 1 1 (p 0) - 1| ≤ _ at b11
    rw [sub_zero] at a1 b01 b10
    have d1 : pd 1 (C.gsh 3) (q s) = C.lam * (C.ya 0 P * C.psiiT 0 0 (p 0) + C.ya 1 P * C.psiiT 1 0 (p 0)) := by
      have h := congrArg (fun F : SF3 ℝ => F (q s)) (C.pdx_gsh3 0)
      change pd 1 (C.gsh 3) (q s) = C.ν * (C.ya 0 P * (C.Λ * C.psiiT 0 0 (p 0)) + C.ya 1 P * (C.Λ * C.psiiT 1 0 (p 0))) at h
      rw [h, ← C.Λν]; ring
    have d2 : pd 2 (C.gsh 3) (q s) = C.lam * (C.ya 0 P * C.psiiT 0 1 (p 0) + C.ya 1 P * C.psiiT 1 1 (p 0)) := by
      have h := congrArg (fun F : SF3 ℝ => F (q s)) (C.pdx_gsh3 1)
      change pd 2 (C.gsh 3) (q s) = C.ν * (C.ya 0 P * (C.Λ * C.psiiT 0 1 (p 0)) + C.ya 1 P * (C.Λ * C.psiiT 1 1 (p 0))) at h
      rw [h, ← C.Λν]; ring
    have u0 : |C.ya 0 P| ≤ 101 / 100 := by rw [abs_le] at a0 ⊢; constructor <;> linarith [a0.1, a0.2]
    have v00 : |C.psiiT 0 0 (p 0)| ≤ 101 / 100 := by rw [abs_le] at b00 ⊢; constructor <;> linarith [b00.1, b00.2]
    have v11 : |C.psiiT 1 1 (p 0)| ≤ 101 / 100 := by rw [abs_le] at b11 ⊢; constructor <;> linarith [b11.1, b11.2]
    have w1 : |C.ya 0 P * C.psiiT 0 0 (p 0) + C.ya 1 P * C.psiiT 1 0 (p 0)| ≤ 101 / 100 * (101 / 100) + 1 / 100 * (1 / 100) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul u0 v00 (abs_nonneg _) (by norm_num)
      · rw [abs_mul]; exact mul_le_mul a1 b10 (abs_nonneg _) (by norm_num)
    have w2 : |C.ya 0 P * C.psiiT 0 1 (p 0) + C.ya 1 P * C.psiiT 1 1 (p 0)| ≤ 101 / 100 * (1 / 100) + 1 / 100 * (101 / 100) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul u0 b01 (abs_nonneg _) (by norm_num)
      · rw [abs_mul]; exact mul_le_mul a1 v11 (abs_nonneg _) (by norm_num)
    have hle := C.lam_pos
    have hc : C.lam⁻¹ * C.lam = 1 := inv_mul_cancel₀ hle.ne'
    rw [d1, d2, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hle]
    have t1 : |p 1| * (C.lam * |C.ya 0 P * C.psiiT 0 0 (p 0) + C.ya 1 P * C.psiiT 1 0 (p 0)|) ≤
        (7 / 4 * C.lam⁻¹) * (C.lam * (101 / 100 * (101 / 100) + 1 / 100 * (1 / 100))) := by gcongr
    have t2 : |p 2| * (C.lam * |C.ya 0 P * C.psiiT 0 1 (p 0) + C.ya 1 P * C.psiiT 1 1 (p 0)|) ≤
        (7 / 4 * C.lam⁻¹) * (C.lam * (101 / 100 * (1 / 100) + 1 / 100 * (101 / 100))) := by gcongr
    have t3 : ∀ x : ℝ, (7 / 4 * C.lam⁻¹) * (C.lam * x) = 7 / 4 * x := fun x => by linear_combination 7 / 4 * x * hc
    rw [t3] at t1 t2
    refine (add_le_add t1 t2).trans (by norm_num)
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => C.gsh 3 (q s)) (s := Icc (0 : ℝ) 1)
    (fun s _ => (q2 s).hasDerivWithinAt) bd (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have z0 : C.gsh 3 (q 0) = 0 := by
    have e1 : C.gsh 3 (q 0) = C.ν * C.YY 0 (fun i => C.gsl i (q 0)) := rfl
    have e2 : (fun i => C.gsl i (q 0)) = ![p 0, 0, 0, 0] := by
      ext i
      fin_cases i
      · rfl
      · change C.Λ * (C.psiiT 0 0 (p 0) * (0 * p 1) + C.psiiT 0 1 (p 0) * (0 * p 2)) = 0; ring
      · change C.Λ * (C.psiiT 1 0 (p 0) * (0 * p 1) + C.psiiT 1 1 (p 0) * (0 * p 2)) = 0; ring
      · rfl
    rw [e1, e2, YY_zero, mul_zero]
  have z1 : q 1 = p := by ext i; fin_cases i <;> simp [hq]
  have h4 : ‖C.gsh 3 (q 1) - C.gsh 3 (q 0)‖ ≤ 19 / 10 * ‖(1 : ℝ) - 0‖ := h3
  rw [z0, z1, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at h4
  linarith

end MHD
