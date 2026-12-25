/-
Lemma 6.2 of the paper: exact control of the state of the model problem at the end of the pulses, by
means of packets.
-/
import Mhd.Stage1.Ratios

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

namespace Config

variable {k : ℕ} (C : Config k)

/-- The translation by `nL` in `θ`. -/
def T (n : ℤ) (F : Prof) : Prof := shT (const (n * C.L)) F

theorem T_vec (n : ℤ) (F : Prof) (t x y θ : ℝ) : C.T n F ![t, x, y, θ] = F ![t, x, y, θ + n * C.L] :=
  shT_vec _ _ _ _ _ _
theorem T_add (n : ℤ) (F G : Prof) : C.T n (F + G) = C.T n F + C.T n G := map_add _ _ _
theorem T_sub (n : ℤ) (F G : Prof) : C.T n (F - G) = C.T n F - C.T n G := map_sub _ _ _
theorem T_neg (n : ℤ) (F : Prof) : C.T n (-F) = -C.T n F := map_neg _ _
theorem T_const_mul (n : ℤ) (c : ℂ) (F : Prof) : C.T n (const c * F) = const c * C.T n F := map_mul _ _ _
theorem T_T (m n : ℤ) (F : Prof) : C.T m (C.T n F) = C.T (m + n) F := by
  rw [T, T, T, shT_shT, ← map_add]; congr 2; push_cast; ring_nf
theorem T_zero (F : Prof) : C.T 0 F = F := by
  rw [T, Int.cast_zero, zero_mul, map_zero, shT_zero]

variable {C}

theorem T_eight {F : Prof} (h : PerT C.P F) (n : ℤ) : C.T (n + 8) F = C.T n F := by
  have : C.T 8 F = F := by
    have e : ((8 : ℤ) : ℝ) * C.L = C.P := by rw [C.P_eq]; norm_num
    rw [T, e]; exact h
  rw [← T_T, this]

/-- A full pulse of area `2L` exchanges the two components. -/
theorem Uop_full₁ {κ : ℝ} {h : Prof} (hh : C.T 4 h = -h) :
    Uop κ (const (2 * C.L)) (0, h) = (const ((κ⁻¹ : ℝ) : ℂ) * C.T 2 h, 0) := by
  have e1 : shT (const (2 * C.L)) h = C.T 2 h := by rw [T]; norm_num
  have e2 : shT (-const (2 * C.L)) h = -C.T 2 h := by
    have : shT (-const (2 * C.L)) h = C.T (-2) h := by rw [T, ← map_neg]; congr 2; push_cast; ring_nf
    rw [this]
    have h3 := congrArg (C.T (-2)) hh
    rw [T_T, T_neg] at h3
    rw [← neg_neg (C.T (-2) h), ← h3]; rfl
  refine Prod.ext ?_ ?_
  · change const (1 / 2) * (shT _ 0 + shT _ 0) + const ((κ⁻¹ : ℝ) / 2 : ℂ) * (shT _ h - shT _ h) = _
    have e3 : (const ((κ⁻¹ : ℝ) / 2 : ℂ) * 2 : Prof) = const ((κ⁻¹ : ℝ) : ℂ) := by
      have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
      rw [e, ← map_mul]; congr 1; ring
    rw [e1, e2, map_zero, map_zero]
    linear_combination C.T 2 h * e3
  · change const ((κ : ℝ) / 2 : ℂ) * (shT _ 0 - shT _ 0) + const (1 / 2) * (shT _ h + shT _ h) = 0
    rw [e1, e2, map_zero, map_zero]; ring

theorem Uop_full₂ {κ : ℝ} {g : Prof} (hg : C.T 4 g = -g) :
    Uop κ (const (2 * C.L)) (g, 0) = (0, const ((κ : ℝ) : ℂ) * C.T 2 g) := by
  have e1 : shT (const (2 * C.L)) g = C.T 2 g := by rw [T]; norm_num
  have e2 : shT (-const (2 * C.L)) g = -C.T 2 g := by
    have : shT (-const (2 * C.L)) g = C.T (-2) g := by rw [T, ← map_neg]; congr 2; push_cast; ring_nf
    rw [this]
    have h3 := congrArg (C.T (-2)) hg
    rw [T_T, T_neg] at h3
    rw [← neg_neg (C.T (-2) g), ← h3]; rfl
  refine Prod.ext ?_ ?_
  · change const (1 / 2) * (shT _ g + shT _ g) + const ((κ⁻¹ : ℝ) / 2 : ℂ) * (shT _ 0 - shT _ 0) = 0
    rw [e1, e2, map_zero, map_zero]; ring
  · change const ((κ : ℝ) / 2 : ℂ) * (shT _ g - shT _ g) + const (1 / 2) * (shT _ 0 + shT _ 0) = _
    have e3 : (const ((κ : ℝ) / 2 : ℂ) * 2 : Prof) = const ((κ : ℝ) : ℂ) := by
      have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
      rw [e, ← map_mul]; congr 1; ring
    rw [e1, e2, map_zero, map_zero]
    linear_combination C.T 2 g * e3

/-- The propagator at a fixed time depends only on the values at that time. -/
theorem Uop_slice {κ : ℝ} {b b' : SF ℝ ℝ} {X X' : Prof × Prof} {t : ℝ} (hb : b t = b' t)
    (h1 : ∀ x y θ : ℝ, X.1 ![t, x, y, θ] = X'.1 ![t, x, y, θ])
    (h2 : ∀ x y θ : ℝ, X.2 ![t, x, y, θ] = X'.2 ![t, x, y, θ]) (x y θ : ℝ) :
    (Uop κ b X).1 ![t, x, y, θ] = (Uop κ b' X').1 ![t, x, y, θ] ∧
      (Uop κ b X).2 ![t, x, y, θ] = (Uop κ b' X').2 ![t, x, y, θ] := by
  have e : ∀ (F G : Prof), (∀ x y θ : ℝ, F ![t, x, y, θ] = G ![t, x, y, θ]) →
      shT b F ![t, x, y, θ] = shT b' G ![t, x, y, θ] ∧
        shT (-b) F ![t, x, y, θ] = shT (-b') G ![t, x, y, θ] := by
    intro F G h
    rw [shT_vec, shT_vec, shT_vec, shT_vec, h, h, coe_neg, coe_neg, Pi.neg_apply, Pi.neg_apply, hb]
    exact ⟨rfl, rfl⟩
  obtain ⟨a1, a2⟩ := e _ _ h1
  obtain ⟨a3, a4⟩ := e _ _ h2
  constructor
  · change _ * (shT b X.1 _ + shT (-b) X.1 _) + _ * (shT b X.2 _ - shT (-b) X.2 _) =
      _ * (shT b' X'.1 _ + shT (-b') X'.1 _) + _ * (shT b' X'.2 _ - shT (-b') X'.2 _)
    rw [a1, a2, a3, a4]
  · change _ * (shT b X.1 _ - shT (-b) X.1 _) + _ * (shT b X.2 _ + shT (-b) X.2 _) =
      _ * (shT b' X'.1 _ - shT (-b') X'.1 _) + _ * (shT b' X'.2 _ + shT (-b') X'.2 _)
    rw [a1, a2, a3, a4]

/-- The state after `n` complete pulses. -/
theorem state_after {h : Prof} (hh : C.T 4 h = -h) {n : ℕ} (hn : n < 2 * C.N) {t : ℝ}
    (ht : n = 0 ∨ C.τ n ≤ t) (x y θ : ℝ) :
    (Even n → (C.Useq (0, h) n).1 ![t, x, y, θ] = 0 ∧
      (C.Useq (0, h) n).2 ![t, x, y, θ] = (const ((C.rr n : ℝ) : ℂ) * h : Prof) ![t, x, y, θ]) ∧
    (¬Even n → (C.Useq (0, h) n).1 ![t, x, y, θ] = (const ((C.rr n : ℝ) : ℂ) * C.T 2 h : Prof) ![t, x, y, θ] ∧
      (C.Useq (0, h) n).2 ![t, x, y, θ] = 0) := by
  have hT2 : C.T 4 (C.T 2 h) = -C.T 2 h := by
    rw [T_T, show (4 : ℤ) + 2 = 2 + 4 by norm_num, ← T_T, hh, T_neg]
  induction n generalizing x y θ with
  | zero =>
    refine ⟨fun _ => ⟨rfl, ?_⟩, fun h => absurd (Even.zero) h⟩
    have : C.rr 0 = 1 := rfl
    rw [this, Complex.ofReal_one, map_one, one_mul]; rfl
  | succ n ih =>
    have ht' : C.τ (n + 1) ≤ t := ht.resolve_left (Nat.succ_ne_zero n)
    have ih' := ih (by omega) (Or.inr ((C.τ_mono (Nat.le_succ n) (by omega)).trans ht'))
    have hb : C.sj (n + 1) t = (const (2 * C.L) : SF ℝ ℝ) t := by
      rw [C.sj_after ht', ar, ite_eq_left hn]; rfl
    by_cases he : Even n
    · refine ⟨fun h' => absurd he (Nat.even_add_one.1 h'), fun _ => ?_⟩
      have h1 := Uop_slice (κ := C.kj (n + 1)) (X := C.Useq (0, h) n)
        (X' := (0, const ((C.rr n : ℝ) : ℂ) * h)) hb (fun x y θ => ((ih' x y θ).1 he).1)
        (fun x y θ => ((ih' x y θ).1 he).2) x y θ
      rw [← Useq_succ, Uop_full₁ (by rw [T_const_mul, hh]; ring)] at h1
      refine ⟨h1.1.trans ?_, h1.2⟩
      rw [C.rr_even he, T_const_mul, Complex.ofReal_mul, map_mul, mul_assoc]
    · refine ⟨fun _ => ?_, fun h' => absurd (Nat.even_add_one.2 he) h'⟩
      have h1 := Uop_slice (κ := C.kj (n + 1)) (X := C.Useq (0, h) n)
        (X' := (const ((C.rr n : ℝ) : ℂ) * C.T 2 h, 0)) hb (fun x y θ => ((ih' x y θ).2 he).1)
        (fun x y θ => ((ih' x y θ).2 he).2) x y θ
      rw [← Useq_succ, Uop_full₂ (by rw [T_const_mul, hT2]; ring)] at h1
      refine ⟨h1.1, h1.2.trans ?_⟩
      have e : C.T 2 (C.T 2 h) = -h := by rw [T_T, ← hh]; norm_num
      rw [C.rr_odd he, T_const_mul, e]
      congr 1
      push_cast
      simp only [map_mul, map_neg]
      ring

/-! ### The packets -/

variable (C)

/-- The function `a_*` of (6.9). -/
def astar (a φ : Prof) : Prof :=
  C.T (-1) (per C.P a + per C.P φ) - C.T (-3) (per C.P a - per C.P φ) -
    C.T (-5) (per C.P a + per C.P φ) + C.T (-7) (per C.P a - per C.P φ)

/-- The data at the time `τ₀`. -/
def Hin (a φ : Prof) : Prof := const ((-(C.rr (2 * C.N - 1))⁻¹ : ℝ) : ℂ) * C.T 2 (C.astar a φ)

variable {C} {a φ : Prof}

theorem PerOK_of {F : Prof} (h : SupT C.L F) : PerOK C.P F := by
  have := C.L_pos
  exact ⟨C.P_pos, C.L, by rw [C.P_eq]; linarith, h⟩

theorem T_four_astar (ha : SupT C.L a) (hφ : SupT C.L φ) : C.T 4 (C.astar a φ) = -C.astar a φ := by
  have h1 := (perT_per (PerOK_of ha)).add (perT_per (PerOK_of hφ))
  have h2 := (perT_per (PerOK_of ha)).sub (perT_per (PerOK_of hφ))
  have e1 := T_eight h1 (-5)
  have e2 := T_eight h2 (-7)
  simp only [astar, T_add, T_sub, T_T] at e1 e2 ⊢
  norm_num at e1 e2 ⊢
  linear_combination e1 - e2

theorem T_four_Hin (ha : SupT C.L a) (hφ : SupT C.L φ) : C.T 4 (C.Hin a φ) = -C.Hin a φ := by
  rw [Hin, T_const_mul, T_T, show (4 : ℤ) + 2 = 2 + 4 by norm_num, ← T_T, T_four_astar ha hφ, T_neg]
  ring

theorem T_two_Hin (ha : SupT C.L a) (hφ : SupT C.L φ) :
    const ((C.rr (2 * C.N - 1) : ℝ) : ℂ) * C.T 2 (C.Hin a φ) = C.astar a φ := by
  have hr := C.rr_ne_zero (2 * C.N - 1)
  have e : (const ((C.rr (2 * C.N - 1) : ℝ) : ℂ) * const ((-(C.rr (2 * C.N - 1))⁻¹ : ℝ) : ℂ) : Prof) = -1 := by
    rw [← map_mul, ← Complex.ofReal_mul, mul_neg, mul_inv_cancel₀ hr]
    push_cast; rw [map_neg, map_one]
  have e2 : C.T 2 (C.T 2 (C.astar a φ)) = -C.astar a φ := by
    rw [T_T, ← T_four_astar ha hφ]; norm_num
  rw [Hin, T_const_mul, e2, ← mul_assoc, e]; ring

/-- The state after all the pulses. -/
theorem state_final (hN : 1 ≤ C.N) (ha : SupT C.L a) (hφ : SupT C.L φ) {t : ℝ} (ht : C.tB ≤ t)
    (x y θ : ℝ) :
    (C.Useq (0, C.Hin a φ) (2 * C.N)).1 ![t, x, y, θ] =
        (const (1 / 2) * (C.T 1 (C.astar a φ) + C.T (-1) (C.astar a φ)) : Prof) ![t, x, y, θ] ∧
      (C.Useq (0, C.Hin a φ) (2 * C.N)).2 ![t, x, y, θ] =
        (const (1 / 2) * (C.T 1 (C.astar a φ) - C.T (-1) (C.astar a φ)) : Prof) ![t, x, y, θ] := by
  have e : 2 * C.N = 2 * C.N - 1 + 1 := by omega
  have hodd : ¬Even (2 * C.N - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨C.N - 1, by omega⟩
  have ht' : C.τ (2 * C.N - 1) ≤ t := (C.τ_mono (by omega) le_rfl).trans ht
  have h1 := fun x y θ => (state_after (T_four_Hin ha hφ) (n := 2 * C.N - 1) (by omega) (Or.inr ht')
    x y θ).2 hodd
  rw [T_two_Hin ha hφ] at h1
  have hb : C.sj (2 * C.N - 1 + 1) t = (const C.L : SF ℝ ℝ) t := by
    rw [← e, C.sj_after ht, ar, ite_eq_right (lt_irrefl _)]; rfl
  have h2 := Uop_slice (κ := C.kj (2 * C.N - 1 + 1)) (X := C.Useq (0, C.Hin a φ) (2 * C.N - 1))
    (X' := (C.astar a φ, 0)) hb (fun x y θ => (h1 x y θ).1) (fun x y θ => (h1 x y θ).2) x y θ
  rw [← Useq_succ, ← e, C.kj_last le_rfl] at h2
  have e1 : shT (const C.L) (C.astar a φ) = C.T 1 (C.astar a φ) := by rw [T, Int.cast_one, one_mul]
  have e2 : shT (-const C.L) (C.astar a φ) = C.T (-1) (C.astar a φ) := by
    rw [T, ← map_neg]; congr 2; push_cast; ring_nf
  constructor
  · refine h2.1.trans ?_
    change (const (1 / 2) * (shT _ (C.astar a φ) + shT _ (C.astar a φ)) +
      const (((1 : ℝ)⁻¹ : ℝ) / 2 : ℂ) * (shT _ 0 - shT _ 0) : Prof) _ = _
    rw [e1, e2, map_zero, map_zero, sub_self, mul_zero, add_zero]
  · refine h2.2.trans ?_
    change (const (((1 : ℝ) : ℝ) / 2 : ℂ) * (shT _ (C.astar a φ) - shT _ (C.astar a φ)) +
      const (1 / 2) * (shT _ 0 + shT _ 0) : Prof) _ = _
    rw [e1, e2, map_zero, map_zero, add_zero, mul_zero, add_zero, Complex.ofReal_one]

/-- The values of the periodic extensions near the points `2Lm`. -/
theorem per_cell {F : Prof} (h : SupT C.L F) (t x y : ℝ) {θ : ℝ} (hθ : |θ| < C.L) (m : ℤ) :
    per C.P F ![t, x, y, θ + 2 * m * C.L] = if (4 : ℤ) ∣ m then F ![t, x, y, θ] else 0 := by
  have hL := C.L_pos
  have hP := C.P_eq
  split_ifs with hm
  · obtain ⟨n, rfl⟩ := hm
    have e : θ + 2 * ((4 * n : ℤ) : ℝ) * C.L = θ + C.P * n := by rw [hP]; push_cast; ring
    rw [e, per_translate (PerOK_of h), per_eq (PerOK_of h) (by rw [hP]; linarith)]
  · refine per_eq_zero (PerOK_of h) h fun n => ?_
    have h1 : (1 : ℝ) ≤ |((m - 4 * n : ℤ) : ℝ)| := by
      have : m - 4 * n ≠ 0 := fun h' => hm ⟨n, by linarith⟩
      exact_mod_cast Int.one_le_abs this
    have e : θ + 2 * m * C.L - C.P * n = θ + 2 * C.L * ((m - 4 * n : ℤ) : ℝ) := by
      rw [hP]; push_cast; ring
    rw [e]
    have h2 : 2 * C.L ≤ |2 * C.L * ((m - 4 * n : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact le_mul_of_one_le_right (by linarith) h1
    have h3 := abs_sub_abs_le_abs_add (2 * C.L * ((m - 4 * n : ℤ) : ℝ)) θ
    rw [add_comm θ]
    linarith

/-- **Lemma 6.2**, the values at the end: for `t ≥ t_B` and `|θ| < L`, near `2Lm`. -/
theorem control_values (hN : 1 ≤ C.N) (ha : SupT C.L a) (hφ : SupT C.L φ) {t : ℝ} (ht : C.tB ≤ t)
    (x y : ℝ) {θ : ℝ} (hθ : |θ| < C.L) :
    ((C.Useq (0, C.Hin a φ) (2 * C.N)).1 ![t, x, y, θ] = a ![t, x, y, θ] ∧
      (C.Useq (0, C.Hin a φ) (2 * C.N)).2 ![t, x, y, θ] = φ ![t, x, y, θ]) ∧
    (C.Useq (0, C.Hin a φ) (2 * C.N)).1 ![t, x, y, θ + 2 * C.L] = φ ![t, x, y, θ] ∧
    (C.Useq (0, C.Hin a φ) (2 * C.N)).1 ![t, x, y, θ - 2 * C.L] = -φ ![t, x, y, θ] := by
  have cA := fun m => per_cell ha t x y hθ m
  have cφ := fun m => per_cell hφ t x y hθ m
  -- the values of `a_*`
  have hs : ∀ m : ℤ, (C.T 1 (C.astar a φ)) ![t, x, y, θ + 2 * m * C.L] =
      (per C.P a ![t, x, y, θ + 2 * m * C.L] + per C.P φ ![t, x, y, θ + 2 * m * C.L]) -
      (per C.P a ![t, x, y, θ + 2 * ((m - 1 : ℤ) : ℝ) * C.L] - per C.P φ ![t, x, y, θ + 2 * ((m - 1 : ℤ) : ℝ) * C.L]) -
      (per C.P a ![t, x, y, θ + 2 * ((m - 2 : ℤ) : ℝ) * C.L] + per C.P φ ![t, x, y, θ + 2 * ((m - 2 : ℤ) : ℝ) * C.L]) +
      (per C.P a ![t, x, y, θ + 2 * ((m - 3 : ℤ) : ℝ) * C.L] - per C.P φ ![t, x, y, θ + 2 * ((m - 3 : ℤ) : ℝ) * C.L]) := by
    intro m
    simp only [astar, T_add, T_sub, T_T, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, T_vec]
    push_cast
    ring_nf
  have hs' : ∀ m : ℤ, (C.T (-1) (C.astar a φ)) ![t, x, y, θ + 2 * m * C.L] =
      (per C.P a ![t, x, y, θ + 2 * ((m - 1 : ℤ) : ℝ) * C.L] + per C.P φ ![t, x, y, θ + 2 * ((m - 1 : ℤ) : ℝ) * C.L]) -
      (per C.P a ![t, x, y, θ + 2 * ((m - 2 : ℤ) : ℝ) * C.L] - per C.P φ ![t, x, y, θ + 2 * ((m - 2 : ℤ) : ℝ) * C.L]) -
      (per C.P a ![t, x, y, θ + 2 * ((m - 3 : ℤ) : ℝ) * C.L] + per C.P φ ![t, x, y, θ + 2 * ((m - 3 : ℤ) : ℝ) * C.L]) +
      (per C.P a ![t, x, y, θ + 2 * ((m - 4 : ℤ) : ℝ) * C.L] - per C.P φ ![t, x, y, θ + 2 * ((m - 4 : ℤ) : ℝ) * C.L]) := by
    intro m
    simp only [astar, T_add, T_sub, T_T, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply, T_vec]
    push_cast
    ring_nf
  have hf := fun θ => state_final hN ha hφ ht x y θ
  have ehalf : ∀ (F : Prof) (p : Pt 4), (const (1 / 2) * F : Prof) p = 1 / 2 * F p := fun _ _ => rfl
  simp only [ehalf, coe_add, coe_sub, Pi.add_apply, Pi.sub_apply] at hf
  have a0 := hs 0
  have a0' := hs' 0
  have a1 := hs 1
  have a1' := hs' 1
  have am := hs (-1)
  have am' := hs' (-1)
  simp only [cA, cφ] at a0 a0' a1 a1' am am'
  norm_num at a0 a0' a1 a1' am am'
  have f0 := hf θ
  have f1 := (hf (θ + 2 * C.L)).1
  have f2 := (hf (θ - 2 * C.L)).1
  rw [a0, a0'] at f0
  rw [a1, a1'] at f1
  have e2 : θ - 2 * C.L = θ + -(2 * C.L) := by ring
  rw [e2] at f2 ⊢
  rw [am, am'] at f2
  refine ⟨⟨f0.1.trans (by ring_nf), f0.2.trans (by ring_nf)⟩, f1.trans (by ring_nf), f2.trans (by ring_nf)⟩

end Config

end MHD
