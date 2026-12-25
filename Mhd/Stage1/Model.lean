/-
Section 6.2 of the paper: the model problem (6.5) and its explicit solution by translations.
-/
import Mhd.Stage1.ModelOp

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

namespace Config

variable {k : ℕ} (C : Config k)

/-- The composition of the propagators of the first `n` pulses. -/
def Useq (X : Prof × Prof) : ℕ → Prof × Prof
  | 0 => X
  | n + 1 => Uop (C.kj (n + 1)) (C.sj (n + 1)) (Useq X n)

/-- The inverse of `Useq`. -/
def Uinv : ℕ → Prof × Prof → Prof × Prof
  | 0, X => X
  | n + 1, X => Uinv n (Uop (C.kj (n + 1)) (-C.sj (n + 1)) X)

theorem Useq_succ (X : Prof × Prof) (n : ℕ) :
    C.Useq X (n + 1) = Uop (C.kj (n + 1)) (C.sj (n + 1)) (C.Useq X n) := rfl

theorem Useq_Uinv (n : ℕ) (X : Prof × Prof) : C.Useq (C.Uinv n X) n = X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [Useq_succ, Uinv, ih, Uop_neg_right (C.kj_pos _).ne']

theorem sep_τ' {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * C.N) : C.τ i < C.τ j - C.Λ⁻¹ := by
  have h1 := C.gap_τ hij hj
  have h2 : C.Λ⁻¹ < 1 / C.L := by
    rw [one_div]
    refine inv_strictAnti₀ C.L_pos ?_
    have h3 := C.L20_le_Λ
    have h4 := C.hL
    have h5 : C.L ^ 1 < C.L ^ 20 := pow_lt_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at h5
    linarith
  linarith

/-- During the pulse number `j` the later pulses have not begun. -/
theorem pulse_shT {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * C.N) (F : Prof) :
    rc (lift 0 (d1 (C.sj i))) * shT (C.sj j) F = rc (lift 0 (d1 (C.sj i))) * F ∧
      rc (lift 0 (d1 (C.sj i))) * shT (-C.sj j) F = rc (lift 0 (d1 (C.sj i))) * F := by
  have key : ∀ b : SF ℝ ℝ, (∀ t, C.sj j t = 0 → b t = 0) →
      rc (lift 0 (d1 (C.sj i))) * shT b F = rc (lift 0 (d1 (C.sj i))) * F := by
    intro b hb
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    change ((d1 (C.sj i) t : ℝ) : ℂ) * shT b F _ = ((d1 (C.sj i) t : ℝ) : ℂ) * F _
    by_cases ht : t ∈ C.pulse i
    · have h1 : C.sj j t = 0 := C.sj_before (ht.2.trans (C.sep_τ hij hj))
      rw [shT_vec, hb t h1, add_zero]
    · have : d1 (C.sj i) t = 0 := itd_d1_sj_zero (n := 0) ht
      rw [this]; simp
  exact ⟨key _ fun _ h => h, key _ fun t h => by rw [coe_neg, Pi.neg_apply, h, neg_zero]⟩

theorem pulse_upA {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * C.N) (κ : ℝ) (X : Prof × Prof) :
    rc (lift 0 (d1 (C.sj i))) * upA κ (C.sj j) X = rc (lift 0 (d1 (C.sj i))) * X.1 := by
  obtain ⟨h1, h2⟩ := C.pulse_shT hij hj X.1
  obtain ⟨h3, h4⟩ := C.pulse_shT hij hj X.2
  have e : (const (1 / 2) : Prof) * 2 = 1 := by
    have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [e, ← map_mul, ← map_one const]; norm_num
  rw [upA]
  linear_combination const (1 / 2) * (h1 + h2) + const ((κ⁻¹ : ℝ) / 2 : ℂ) * (h3 - h4) +
    rc (lift 0 (d1 (C.sj i))) * X.1 * e

theorem pulse_upH {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * C.N) (κ : ℝ) (X : Prof × Prof) :
    rc (lift 0 (d1 (C.sj i))) * upH κ (C.sj j) X = rc (lift 0 (d1 (C.sj i))) * X.2 := by
  obtain ⟨h1, h2⟩ := C.pulse_shT hij hj X.1
  obtain ⟨h3, h4⟩ := C.pulse_shT hij hj X.2
  have e : (const (1 / 2) : Prof) * 2 = 1 := by
    have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [e, ← map_mul, ← map_one const]; norm_num
  rw [upH]
  linear_combination const (1 / 2) * (h3 + h4) + const ((κ : ℝ) / 2 : ℂ) * (h1 - h2) +
    rc (lift 0 (d1 (C.sj i))) * X.2 * e

/-- The coefficients of the model problem after `n` pulses. -/
def sP (n : ℕ) : SF ℝ ℝ := ∑ j ∈ Finset.Icc 1 n, const (C.kj j) * d1 (C.sj j)
def sM (n : ℕ) : SF ℝ ℝ := ∑ j ∈ Finset.Icc 1 n, const (C.kj j)⁻¹ * d1 (C.sj j)

theorem slow_time (f : SF ℝ ℝ) (i : Fin 4) (hi : i ≠ 0) : pd i (rc (lift 0 f)) = 0 := by
  rw [pd_ofReal, pd_lift_ne (Ne.symm hi), map_zero]

theorem mul_sM {n m : ℕ} (hnm : n < m) (hm : m ≤ 2 * C.N) (κ : ℝ) (X : Prof × Prof) :
    rc (lift 0 (C.sM n)) * upH κ (C.sj m) X = rc (lift 0 (C.sM n)) * X.2 ∧
    rc (lift 0 (C.sM n)) * upA κ (C.sj m) X = rc (lift 0 (C.sM n)) * X.1 := by
  simp only [sM, map_sum, Finset.sum_mul]
  constructor
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have := C.pulse_upH (show j < m by omega) hm κ X
    simp only [map_mul]
    linear_combination rc (lift 0 (const (C.kj j)⁻¹)) * this
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have := C.pulse_upA (show j < m by omega) hm κ X
    simp only [map_mul]
    linear_combination rc (lift 0 (const (C.kj j)⁻¹)) * this

theorem mul_sP {n m : ℕ} (hnm : n < m) (hm : m ≤ 2 * C.N) (κ : ℝ) (X : Prof × Prof) :
    rc (lift 0 (C.sP n)) * upH κ (C.sj m) X = rc (lift 0 (C.sP n)) * X.2 ∧
    rc (lift 0 (C.sP n)) * upA κ (C.sj m) X = rc (lift 0 (C.sP n)) * X.1 := by
  simp only [sP, map_sum, Finset.sum_mul]
  constructor
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have := C.pulse_upH (show j < m by omega) hm κ X
    simp only [map_mul]
    linear_combination rc (lift 0 (const (C.kj j))) * this
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have := C.pulse_upA (show j < m by omega) hm κ X
    simp only [map_mul]
    linear_combination rc (lift 0 (const (C.kj j))) * this

theorem pd3_upA (κ : ℝ) (b : SF ℝ ℝ) (X : Prof × Prof) {i : Fin 4} (hi : i ≠ 0) :
    pd i (upA κ b X) = upA κ b (pd i X.1, pd i X.2) := by
  simp only [upA, pd_mul, pd_const, map_add, map_sub, pd_shT_ne _ _ hi]; ring
theorem pd3_upH (κ : ℝ) (b : SF ℝ ℝ) (X : Prof × Prof) {i : Fin 4} (hi : i ≠ 0) :
    pd i (upH κ b X) = upH κ b (pd i X.1, pd i X.2) := by
  simp only [upH, pd_mul, pd_const, map_add, map_sub, pd_shT_ne _ _ hi]; ring

theorem sM_succ (n : ℕ) : C.sM (n + 1) = C.sM n + const (C.kj (n + 1))⁻¹ * d1 (C.sj (n + 1)) :=
  Finset.sum_Icc_succ_top (by omega) _
theorem sP_succ (n : ℕ) : C.sP (n + 1) = C.sP n + const (C.kj (n + 1)) * d1 (C.sj (n + 1)) :=
  Finset.sum_Icc_succ_top (by omega) _

/-- The derivative in time of the composition of the propagators. -/
theorem pd0_Useq (Y : Prof × Prof) {n : ℕ} (hn : n ≤ 2 * C.N) :
    pd 0 (C.Useq Y n).1 = (C.Useq (pd 0 Y.1, pd 0 Y.2) n).1 +
        rc (lift 0 (C.sM n)) * pd 3 (C.Useq Y n).2 ∧
      pd 0 (C.Useq Y n).2 = (C.Useq (pd 0 Y.1, pd 0 Y.2) n).2 +
        rc (lift 0 (C.sP n)) * pd 3 (C.Useq Y n).1 := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  induction n with
  | zero =>
    have e1 : C.sM 0 = 0 := rfl
    have e2 : C.sP 0 = 0 := rfl
    rw [e1, e2]
    simp only [map_zero, zero_mul, add_zero]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hκ := (C.kj_pos (n + 1)).ne'
    set κ := C.kj (n + 1)
    set b := C.sj (n + 1)
    set X := C.Useq Y n with hX
    set X' := C.Useq (pd 0 Y.1, pd 0 Y.2) n with hX'
    -- the earlier pulses commute with the last propagator
    have eA : ∀ F G : Prof, upA κ b (rc (lift 0 (C.sM n)) * F, rc (lift 0 (C.sP n)) * G) =
        rc (lift 0 (C.sM n)) * F := by
      intro F G
      have a1 := (C.mul_sM (Nat.lt_succ_self n) hn κ (F, 0)).2
      have a2 := (C.mul_sP (Nat.lt_succ_self n) hn κ (0, G)).2
      change _ * upA κ b (F, 0) = _ at a1
      change _ * upA κ b (0, G) = _ at a2
      have s1 : ∀ f : SF ℝ ℝ, ∀ b, shT b (rc (lift 0 f)) = rc (lift 0 f) := fun f b =>
        (Slow.rc (slow_lift f)).shT b
      simp only [upA, map_mul, s1, map_zero, mul_zero, add_zero, sub_zero, zero_add] at a1 a2 ⊢
      linear_combination a1 + a2
    have eH : ∀ F G : Prof, upH κ b (rc (lift 0 (C.sM n)) * F, rc (lift 0 (C.sP n)) * G) =
        rc (lift 0 (C.sP n)) * G := by
      intro F G
      have a1 := (C.mul_sM (Nat.lt_succ_self n) hn κ (F, 0)).1
      have a2 := (C.mul_sP (Nat.lt_succ_self n) hn κ (0, G)).1
      change _ * upH κ b (F, 0) = _ at a1
      change _ * upH κ b (0, G) = _ at a2
      have s1 : ∀ f : SF ℝ ℝ, ∀ b, shT b (rc (lift 0 f)) = rc (lift 0 f) := fun f b =>
        (Slow.rc (slow_lift f)).shT b
      simp only [upH, map_mul, s1, map_zero, mul_zero, add_zero, sub_zero, zero_add] at a1 a2 ⊢
      linear_combination a1 + a2
    have hsum : (pd 0 X.1, pd 0 X.2) = X' + (rc (lift 0 (C.sM n)) * pd 3 X.2,
        rc (lift 0 (C.sP n)) * pd 3 X.1) := Prod.ext ih1 ih2
    constructor
    · change pd 0 (upA κ b X) = upA κ b X' + rc (lift 0 (C.sM (n + 1))) * pd 3 (upH κ b X)
      have a1 := (C.mul_sM (Nat.lt_succ_self n) hn κ (pd 3 X.1, pd 3 X.2)).1
      change _ * upH κ b _ = _ at a1
      rw [pd0_upA hκ, hsum]
      have := congrArg Prod.fst (Uop_add κ b X' (rc (lift 0 (C.sM n)) * pd 3 X.2,
        rc (lift 0 (C.sP n)) * pd 3 X.1))
      change upA κ b (X' + _) = upA κ b X' + upA κ b _ at this
      rw [this, eA, sM_succ, pd3_upH κ b X h3, map_add, rc_add, map_mul, rc_mul, SF.lift_const, rc_const]
      linear_combination -a1
    · change pd 0 (upH κ b X) = upH κ b X' + rc (lift 0 (C.sP (n + 1))) * pd 3 (upA κ b X)
      have a1 := (C.mul_sP (Nat.lt_succ_self n) hn κ (pd 3 X.1, pd 3 X.2)).2
      change _ * upA κ b _ = _ at a1
      rw [pd0_upH κ b X hκ, hsum]
      have := congrArg Prod.snd (Uop_add κ b X' (rc (lift 0 (C.sM n)) * pd 3 X.2,
        rc (lift 0 (C.sP n)) * pd 3 X.1))
      change upH κ b (X' + _) = upH κ b X' + upH κ b _ at this
      rw [this, eH, sP_succ, pd3_upA κ b X h3, map_add, rc_add, map_mul, rc_mul, SF.lift_const, rc_const]
      linear_combination -a1

/-- Solutions of the model problem (6.5). -/
structure Sol (A H SA SH : Prof) : Prop where
  eqA : pd 0 A = rc (lift 0 C.sigM) * pd 3 H + SA
  eqH : pd 0 H = rc (lift 0 C.sigP) * pd 3 A + SH

variable {C}

/-- The derivatives in `z` and `θ` of a solution are solutions. -/
theorem Sol.dz {A H SA SH : Prof} (h : C.Sol A H SA SH) {i : Fin 4} (hi : i ≠ 0) :
    C.Sol (pd i A) (pd i H) (pd i SA) (pd i SH) where
  eqA := by
    rw [pd_comm, h.eqA, map_add, pd_mul, slow_time _ i hi, pd_comm i 3]; ring
  eqH := by
    rw [pd_comm, h.eqH, map_add, pd_mul, slow_time _ i hi, pd_comm i 3]; ring

theorem Sol.add {A H SA SH A' H' SA' SH' : Prof} (h : C.Sol A H SA SH) (h' : C.Sol A' H' SA' SH') :
    C.Sol (A + A') (H + H') (SA + SA') (SH + SH') where
  eqA := by rw [map_add, h.eqA, h'.eqA, map_add]; ring
  eqH := by rw [map_add, h.eqH, h'.eqH, map_add]; ring

variable (C)

/-- The solution of the model problem with the sources `S` and the data `X₀` at `τ₀`. -/
def solve (X₀ S : Prof × Prof) : Prof × Prof :=
  C.Useq (X₀ + (prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).1, prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).2)) (2 * C.N)

theorem solve_sol (X₀ S : Prof × Prof) (h1 : pd 0 X₀.1 = 0) (h2 : pd 0 X₀.2 = 0) :
    C.Sol (C.solve X₀ S).1 (C.solve X₀ S).2 S.1 S.2 := by
  obtain ⟨e1, e2⟩ := C.pd0_Useq (X₀ + (prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).1,
    prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).2)) le_rfl
  have hY : (pd 0 (X₀ + (prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).1,
      prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).2)).1, pd 0 (X₀ + (prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).1,
      prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).2)).2) = C.Uinv (2 * C.N) S := by
    refine Prod.ext ?_ ?_
    · change pd 0 (X₀.1 + prim 0 _ _) = _
      rw [map_add, h1, pd_prim_self, zero_add]
    · change pd 0 (X₀.2 + prim 0 _ _) = _
      rw [map_add, h2, pd_prim_self, zero_add]
  rw [hY, C.Useq_Uinv] at e1 e2
  exact ⟨e1.trans (add_comm _ _), e2.trans (add_comm _ _)⟩

theorem Uop_apply_zero {κ : ℝ} {b : SF ℝ ℝ} (X : Prof × Prof) {t : ℝ} (hb : b t = 0) (x y θ : ℝ) :
    (Uop κ b X).1 ![t, x, y, θ] = X.1 ![t, x, y, θ] ∧ (Uop κ b X).2 ![t, x, y, θ] = X.2 ![t, x, y, θ] := by
  have h : ∀ F : Prof, shT b F ![t, x, y, θ] = F ![t, x, y, θ] ∧
      shT (-b) F ![t, x, y, θ] = F ![t, x, y, θ] := fun F => by
    rw [shT_vec, shT_vec, coe_neg, Pi.neg_apply, hb, neg_zero, add_zero]; exact ⟨rfl, rfl⟩
  constructor
  · change (1 / 2 : ℂ) * (shT b X.1 _ + shT (-b) X.1 _) + _ * (shT b X.2 _ - shT (-b) X.2 _) = _
    rw [(h X.1).1, (h X.1).2, (h X.2).1, (h X.2).2]; ring
  · change _ * (shT b X.1 _ - shT (-b) X.1 _) + (1 / 2 : ℂ) * (shT b X.2 _ + shT (-b) X.2 _) = _
    rw [(h X.1).1, (h X.1).2, (h X.2).1, (h X.2).2]; ring

/-- The values of the solution at the time `τ₀`. -/
theorem solve_init (X₀ S : Prof × Prof) (x y θ : ℝ) :
    (C.solve X₀ S).1 ![C.τ 0, x, y, θ] = X₀.1 ![C.τ 0, x, y, θ] ∧
      (C.solve X₀ S).2 ![C.τ 0, x, y, θ] = X₀.2 ![C.τ 0, x, y, θ] := by
  have key : ∀ (Y : Prof × Prof) (n : ℕ), n ≤ 2 * C.N →
      (C.Useq Y n).1 ![C.τ 0, x, y, θ] = Y.1 ![C.τ 0, x, y, θ] ∧
        (C.Useq Y n).2 ![C.τ 0, x, y, θ] = Y.2 ![C.τ 0, x, y, θ] := by
    intro Y n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h0 : C.sj (n + 1) (C.τ 0) = 0 := C.sj_before (C.sep_τ (Nat.succ_pos n) hn)
      obtain ⟨u1, u2⟩ := Uop_apply_zero (κ := C.kj (n + 1)) (C.Useq Y n) h0 x y θ
      rw [Useq_succ]
      exact ⟨u1.trans i1, u2.trans i2⟩
  obtain ⟨k1, k2⟩ := key (X₀ + (prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).1,
    prim 0 (C.τ 0) (C.Uinv (2 * C.N) S).2)) (2 * C.N) le_rfl
  have hp : ∀ F : Prof, prim 0 (C.τ 0) F ![C.τ 0, x, y, θ] = 0 := fun F => prim_base F rfl
  constructor
  · refine k1.trans ?_
    change X₀.1 _ + prim 0 _ _ _ = _
    rw [hp, add_zero]
  · refine k2.trans ?_
    change X₀.2 _ + prim 0 _ _ _ = _
    rw [hp, add_zero]

/-! ### Properties preserved by the solution operator -/

/-- A property of functions which is preserved by all the operations used in `solve`. -/
structure Stable (Q : Prof → Prop) : Prop where
  add : ∀ F G, Q F → Q G → Q (F + G)
  smul : ∀ (c : ℂ) F, Q F → Q (const c * F)
  sh : ∀ b F, Q F → Q (shT b F)
  pr : ∀ a F, Q F → Q (prim 0 a F)

theorem Stable.sub {Q : Prof → Prop} (h : Stable Q) {F G : Prof} (hF : Q F) (hG : Q G) : Q (F - G) := by
  have := h.add F (const (-1) * G) hF (h.smul _ _ hG)
  rwa [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at this

theorem Stable.Uop {Q : Prof → Prop} (h : Stable Q) {κ : ℝ} {b : SF ℝ ℝ} {X : Prof × Prof}
    (h1 : Q X.1) (h2 : Q X.2) : Q (Uop κ b X).1 ∧ Q (MHD.Uop κ b X).2 :=
  ⟨h.add _ _ (h.smul _ _ (h.add _ _ (h.sh _ _ h1) (h.sh _ _ h1)))
    (h.smul _ _ (h.sub (h.sh _ _ h2) (h.sh _ _ h2))),
   h.add _ _ (h.smul _ _ (h.sub (h.sh _ _ h1) (h.sh _ _ h1)))
    (h.smul _ _ (h.add _ _ (h.sh _ _ h2) (h.sh _ _ h2)))⟩

theorem Stable.solve {Q : Prof → Prop} (h : Stable Q) {X₀ S : Prof × Prof} (h1 : Q X₀.1) (h2 : Q X₀.2)
    (h3 : Q S.1) (h4 : Q S.2) : Q (C.solve X₀ S).1 ∧ Q (C.solve X₀ S).2 := by
  have k1 : ∀ (n : ℕ) (X : Prof × Prof), Q X.1 → Q X.2 → Q (C.Useq X n).1 ∧ Q (C.Useq X n).2 := by
    intro n X
    induction n with
    | zero => exact fun a b => ⟨a, b⟩
    | succ n ih => intro a b; exact h.Uop (ih a b).1 (ih a b).2
  have k2 : ∀ (n : ℕ) (X : Prof × Prof), Q X.1 → Q X.2 → Q (C.Uinv n X).1 ∧ Q (C.Uinv n X).2 := by
    intro n
    induction n with
    | zero => exact fun X a b => ⟨a, b⟩
    | succ n ih =>
      intro X a b
      have := h.Uop (κ := C.kj (n + 1)) (b := -C.sj (n + 1)) (X := X) a b
      exact ih _ this.1 this.2
  obtain ⟨u1, u2⟩ := k2 (2 * C.N) S h3 h4
  exact k1 _ _ (h.add _ _ h1 (h.pr _ _ u1)) (h.add _ _ h2 (h.pr _ _ u2))

theorem stable_supZ (R : ℝ) : Stable (SupZ R) where
  add _ _ h h' := h.add h'
  smul _ _ h := h.mul_left _
  sh b _ h := h.shT b
  pr a _ h := h.prim0 a

theorem shT_prim0 (c a : ℝ) (F : Prof) : shT (const c) (prim 0 a F) = prim 0 a (shT (const c) F) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have e : ∀ s θ, Function.update (![t, x, y, θ] : Pt 4) 0 s = ![s, x, y, θ] := by
    intro s θ; ext i; fin_cases i <;> simp
  rw [shT_vec, prim_apply, prim_apply]
  simp only [e, shT_vec, const_apply]
  rfl

theorem stable_perT (P : ℝ) : Stable (PerT P) where
  add _ _ h h' := h.add h'
  smul _ _ h := (Slow.const _).perT.mul h
  sh b _ h := h.shT b
  pr a F h := by rw [PerT, shT_prim0, h]

end Config

end MHD
