/-
Section 6 of the paper: the ratios of the numbers `κ_j`, (6.1), and the smallness of `𝗐₁`, (6.4).
-/
import Mhd.Stage1.PerTheta

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem ev_Lc {k : ℕ} : ∀ᶠ C in ev k, (4 : ℝ) ≤ C.L ^ C.c := by
  filter_upwards [ev_L (k := k) fun _ c => (4 : ℝ) ^ (1 / c)] with C hC
  have hc := C.c_pos
  calc (4 : ℝ) = ((4 : ℝ) ^ (1 / C.c)) ^ C.c := by
        rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
    _ ≤ C.L ^ C.c := Real.rpow_le_rpow (by positivity) hC hc.le

namespace Config

variable {k : ℕ} (C : Config k)

theorem kj_sq {j : ℕ} (hj : j ≤ 2 * C.N) :
    C.kj j = C.Ψ 1 1 (C.τ j) ^ 2 + C.Ψ 0 1 (C.τ j) ^ 2 := by
  rw [C.kj_eq hj, kapT_apply]; ring

/-- (6.1), first part. -/
theorem kj_ratio₁ {i : ℕ} (hi : i < C.N) : C.L ^ C.c / 2 * C.kj (2 * i + 1) ≤ C.kj (2 * i) := by
  rw [C.kj_sq (by omega), C.kj_sq (by omega)]; exact C.lin.ratio₁ i hi

/-- (6.1), second part. -/
theorem kj_ratio₂ {i : ℕ} (hi : i < C.N) : C.L ^ C.c / 2 * C.kj (2 * i + 1) ≤ C.kj (2 * i + 2) := by
  rw [C.kj_sq (by omega), C.kj_sq (by omega)]; exact C.lin.ratio₂ i hi

variable {C}

theorem rho_even (hL : 4 ≤ C.L ^ C.c) {i : ℕ} (hi : i < C.N) :
    (C.rho (2 * i))⁻¹ = C.kj (2 * i + 1) / C.kj (2 * i) := by
  have h1 := C.kj_ratio₁ hi
  have h2 := C.kj_pos (2 * i + 1)
  have h3 := C.kj_pos (2 * i)
  have h4 : 1 ≤ C.kj (2 * i) / C.kj (2 * i + 1) := by
    rw [le_div_iff₀ h2, one_mul]
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left h2.le (by linarith)
  rw [rho, max_eq_right h4, inv_div]

theorem rho_odd (hL : 4 ≤ C.L ^ C.c) {i : ℕ} (hi : i < C.N) : (C.rho (2 * i + 1))⁻¹ = 1 := by
  have h1 := C.kj_ratio₂ hi
  have h2 := C.kj_pos (2 * i + 1)
  have h3 := C.kj_pos (2 * i + 2)
  have h4 : C.kj (2 * i + 1) / C.kj (2 * i + 1 + 1) ≤ 1 := by
    rw [div_le_one h3]
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left h2.le (by linarith)
  rw [rho, max_eq_left h4, inv_one]

/-- `𝗐₁ = ∏_{i=1}^{N-1} κ_{2i+1}/κ_{2i}`. -/
theorem wj_one_eq (hL : 4 ≤ C.L ^ C.c) (hN : 1 ≤ C.N) :
    C.wj 1 = ∏ i ∈ Finset.Ico 1 C.N, C.kj (2 * i + 1) / C.kj (2 * i) := by
  have key : ∀ n, 1 ≤ n → n ≤ C.N → ∏ i ∈ Finset.Ico 1 (2 * n), (C.rho i)⁻¹ =
      ∏ i ∈ Finset.Ico 1 n, C.kj (2 * i + 1) / C.kj (2 * i) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have e : Finset.Ico 1 (2 * 1) = {1} := by decide
      rw [e, Finset.prod_singleton, Finset.Ico_self, Finset.prod_empty]
      exact rho_odd hL (i := 0) (by omega)
    | succ n hn ih =>
      intro hn'
      have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [e, Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
        Finset.prod_Ico_succ_top hn, ih (by omega), rho_even hL (by omega), rho_odd hL (by omega),
        mul_one]
  exact key C.N hN le_rfl

variable (C)

/-- The numbers `𝗋_n` of the proof of Lemma 6.2. -/
def rr : ℕ → ℝ
  | 0 => 1
  | n + 1 => if Even n then (C.kj (n + 1))⁻¹ * rr n else -C.kj (n + 1) * rr n

theorem rr_even {n : ℕ} (h : Even n) : C.rr (n + 1) = (C.kj (n + 1))⁻¹ * C.rr n := by
  rw [rr, ite_eq_left h]
theorem rr_odd {n : ℕ} (h : ¬Even n) : C.rr (n + 1) = -C.kj (n + 1) * C.rr n := by
  rw [rr, ite_eq_right h]

theorem rr_ne_zero (n : ℕ) : C.rr n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    have := (C.kj_pos (n + 1)).ne'
    by_cases h : Even n
    · rw [C.rr_even h]; exact mul_ne_zero (inv_ne_zero this) ih
    · rw [C.rr_odd h]; exact mul_ne_zero (neg_ne_zero.2 this) ih

variable {C}

/-- `|𝗋_{2N-1}|⁻¹ = κ₁ 𝗐₁`. -/
theorem abs_rr_inv (hL : 4 ≤ C.L ^ C.c) (hN : 1 ≤ C.N) :
    |(C.rr (2 * C.N - 1))⁻¹| = C.kj 1 * C.wj 1 := by
  have key : ∀ n, |(C.rr (2 * n + 1))⁻¹| =
      C.kj 1 * ∏ i ∈ Finset.Ico 1 (n + 1), C.kj (2 * i + 1) / C.kj (2 * i) := by
    intro n
    induction n with
    | zero =>
      rw [mul_zero, zero_add, C.rr_even (n := 0) ⟨0, rfl⟩]
      have : C.rr 0 = 1 := rfl
      rw [this, mul_one, inv_inv, abs_of_pos (C.kj_pos _), Finset.Ico_self, Finset.prod_empty, mul_one]
    | succ n ih =>
      have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
      have e2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ← ih, e, e2,
        C.rr_even (n := 2 * n + 1 + 1) ⟨n + 1, by ring⟩,
        C.rr_odd (n := 2 * n + 1) (Nat.not_even_iff_odd.2 ⟨n, rfl⟩)]
      have h1 := C.kj_pos (2 * n + 1 + 1)
      have h2 := C.kj_pos (2 * n + 1 + 1 + 1)
      rw [mul_inv, mul_inv, inv_inv, abs_mul, abs_mul, abs_of_pos h2, inv_neg, abs_neg,
        abs_of_pos (inv_pos.2 h1)]
      ring
  have e : 2 * C.N - 1 = 2 * (C.N - 1) + 1 := by omega
  rw [e, key, wj_one_eq hL hN, Nat.sub_add_cancel hN]

/-- **(6.4):** `𝗐₁ ≤ Λ^{1-q²}`. -/
theorem wj_one_le (hL : 4 ≤ C.L ^ C.c) (hN : 1 ≤ C.N) : C.wj 1 ≤ (C.Λ ^ (qq k ^ 2 - 1))⁻¹ := by
  have L0 := C.L_pos
  have hc := C.c_pos
  set b := C.L ^ (C.c / 2) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos L0 _
  have hbb : b * b = C.L ^ C.c := by rw [hb, ← Real.rpow_add L0]; congr 1; ring
  have hb2 : 2 ≤ b := by nlinarith
  have h1 : ∀ i ∈ Finset.Ico 1 C.N, C.kj (2 * i + 1) / C.kj (2 * i) ≤ b⁻¹ := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h2 := C.kj_ratio₁ hi.2
    have h3 := C.kj_pos (2 * i + 1)
    have h4 := C.kj_pos (2 * i)
    rw [div_le_iff₀ h4, ← div_eq_inv_mul, le_div_iff₀ hb0]
    refine le_trans ?_ h2
    rw [← hbb]
    nlinarith [mul_pos h3 hb0]
  have h2 : C.wj 1 ≤ (b⁻¹) ^ (C.N - 1) := by
    rw [wj_one_eq hL hN]
    refine (Finset.prod_le_prod₀ (fun i _ => (div_pos (C.kj_pos _) (C.kj_pos _)).le) h1).trans ?_
    rw [Finset.prod_const, Nat.card_Ico]
  refine h2.trans ?_
  rw [inv_pow]
  refine inv_anti₀ (pow_pos C.Λ_pos _) ?_
  rw [C.Λ_eq, ← pow_mul, hb, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]
  refine Real.rpow_le_rpow_of_exponent_le C.one_le_L ?_
  have hq := qq_ge k
  have hN2 : 2 * C.Q₁ * (qq k : ℝ) ^ 2 / C.c ≤ C.N := by
    change _ ≤ ((NN k C.Q₁ C.c : ℕ) : ℝ)
    unfold NN; exact Nat.le_ceil _
  rw [div_le_iff₀ hc] at hN2
  have hQ : (1 : ℝ) ≤ C.Q₁ := by exact_mod_cast (by have := C.hQ₁; omega : 1 ≤ C.Q₁)
  have hc1 := C.c_le
  have hq2 : 1 ≤ qq k ^ 2 := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub hN, Nat.cast_sub hq2]
  nlinarith

end Config

end MHD
