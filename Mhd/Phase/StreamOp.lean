/-
Section 5.4 of the paper: the stream function `𝓑Z` of a vorticity `Z` (Lemma 5.4).
-/
import Mhd.Phase.OpBounds

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-- `𝓛_r = 𝓛 - κ ∂_θ²`. -/
def lr (F : Prof) : Prof := C.lp F - rc C.kap * pd 3 (pd 3 F)

/-- The operator `κ⁻¹ 𝖨²`. -/
def K2 (F : Prof) : Prof := rc C.kapi * C.In (C.In F)

/-- The functions `Ξ_i` of (5.11). -/
def Xi (Z : Prof) : ℕ → Prof
  | 0 => C.K2 Z
  | i + 1 => -C.K2 (C.lr (Xi Z i))

/-- The oscillating part `𝓑_osc Z = ∑_{i ≤ J} Ξ_i`. -/
def NS (Z : Prof) : Prof := ∑ i ∈ Finset.range (JJ k + 1), C.Xi Z i

/-- `ν² 𝖬Z`. -/
def nav (Z : Prof) : Prof := const ((C.ν : ℝ) : ℂ) ^ 2 * C.av Z

/-- **The stream function** `𝓑Z = 𝓑_osc Z + 𝓢[ν² 𝖬Z]`. -/
def Bo (Z : Prof) : Prof := C.NS Z + C.Sl (C.nav Z)

/-- The oscillating part of the error. -/
def Ef (Z : Prof) : Prof := C.lr (C.Xi Z (JJ k))

/-- The slow part of the error. -/
def Es (Z : Prof) : Prof := const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.slap (C.Sl (C.nav Z)) - C.av Z

theorem Xi_zero (Z : Prof) : C.Xi Z 0 = C.K2 Z := rfl
theorem Xi_succ (Z : Prof) (i : ℕ) : C.Xi Z (i + 1) = -C.K2 (C.lr (C.Xi Z i)) := rfl

variable {C} {Z Z' F : Prof} {R : ℝ}

theorem ν_mul_inv4 : (const ((C.ν : ℝ) : ℂ) : Prof) * const ((C.ν⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← map_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ C.ν_pos.ne', Complex.ofReal_one, map_one]

theorem kap_mul_kapi' : rc C.kap * rc C.kapi = 1 := by
  rw [← map_mul, C.kap_mul_kapi, map_one]

theorem _root_.MHD.PerT.lr (h : PerT C.P F) : PerT C.P (C.lr F) :=
  h.lp.sub (slow_kap.perT.mul ((h.pd 3).pd 3))
theorem _root_.MHD.PerT.K2 (h : PerT C.P F) : PerT C.P (C.K2 F) := slow_kapi.perT.mul h.In.In
theorem _root_.MHD.PerT.Xi (h : PerT C.P Z) (i : ℕ) : PerT C.P (C.Xi Z i) := by
  induction i with
  | zero => exact h.K2
  | succ i ih => exact ih.lr.K2.neg
theorem _root_.MHD.PerT.NS (h : PerT C.P Z) : PerT C.P (C.NS Z) := PerT.sum fun i _ => h.Xi i
theorem _root_.MHD.PerT.Bo (h : PerT C.P Z) : PerT C.P (C.Bo Z) := h.NS.add (slow_Sl _).perT

theorem _root_.MHD.SupZ.lr (h : SupZ R F) : SupZ R (C.lr F) := h.lp.sub (((h.pd 3).pd 3).mul_left _)
theorem _root_.MHD.SupZ.K2 (h : SupZ R F) : SupZ R (C.K2 F) := h.In.In.mul_left _
theorem _root_.MHD.SupZ.Xi (h : SupZ R Z) (i : ℕ) : SupZ R (C.Xi Z i) := by
  induction i with
  | zero => exact h.K2
  | succ i ih => exact ih.lr.K2.neg
theorem _root_.MHD.SupZ.NS (h : SupZ R Z) : SupZ R (C.NS Z) := SupZ.sum fun i _ => h.Xi i
theorem _root_.MHD.SupZ.nav (h : SupZ R Z) : SupZ R (C.nav Z) := h.av.mul_left _
theorem _root_.MHD.SupZ.Ef (h : SupZ R Z) : SupZ R (C.Ef Z) := (h.Xi _).lr

theorem slow_nav (h : PerT C.P Z) : Slow (C.nav Z) := by
  have : (const ((C.ν : ℝ) : ℂ) ^ 2 : Prof) = const (((C.ν : ℝ) : ℂ) ^ 2) := (map_pow _ _ _).symm
  rw [nav, this]; exact (Slow.const _).mul (slow_av h)

/-- `∂_θ² 𝖨²F = F - 𝖬F`. -/
theorem pd3_pd3_In_In (h : PerT C.P F) : pd 3 (pd 3 (C.In (C.In F))) = F - C.av F := by
  rw [pd3_In h.In, av_In h, sub_zero, pd3_In h]

theorem kap_pd3_K2 (h : PerT C.P F) : rc C.kap * pd 3 (pd 3 (C.K2 F)) = F - C.av F := by
  have h1 : pd 3 (pd 3 (C.K2 F)) = rc C.kapi * pd 3 (pd 3 (C.In (C.In F))) := by
    have hs := slow_kapi (C := C)
    rw [Slow] at hs
    rw [K2, pd_mul, hs, mul_zero, add_zero, pd_mul, hs, mul_zero, add_zero]
  rw [h1, pd3_pd3_In_In h, ← mul_assoc, kap_mul_kapi', one_mul]

theorem av_K2 (h : PerT C.P F) : C.av (C.K2 F) = 0 := by
  rw [K2, av_slow_mul slow_kapi, av_In h.In, mul_zero]

/-- All the `Ξ_i` have zero average. -/
theorem av_Xi (h : PerT C.P Z) (i : ℕ) : C.av (C.Xi Z i) = 0 := by
  cases i with
  | zero => exact av_K2 h
  | succ i => rw [Xi_succ, av_neg, av_K2 (h.Xi i).lr, neg_zero]

theorem av_NS (h : PerT C.P Z) : C.av (C.NS Z) = 0 := by
  rw [NS, av_sum]; exact Finset.sum_eq_zero fun i _ => av_Xi h i

theorem slap_zero : C.slap (0 : Prof) = 0 := by rw [slap]; simp

theorem av_lr_Xi (h : PerT C.P Z) (i : ℕ) : C.av (C.lr (C.Xi Z i)) = 0 := by
  rw [lr, av_sub, av_lp (h.Xi i), av_Xi h i, slap_zero, mul_zero, av_slow_mul slow_kap,
    av_pd3 ((h.Xi i).pd 3), mul_zero, sub_zero]

/-- The telescoping sum: `𝓛 𝓑_osc Z = Z - 𝖬Z + 𝓛_r Ξ_J`. -/
theorem lp_sum_Xi (h : PerT C.P Z) (n : ℕ) :
    C.lp (∑ i ∈ Finset.range (n + 1), C.Xi Z i) = Z - C.av Z + C.lr (C.Xi Z n) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have h1 := kap_pd3_K2 h
    rw [← h1, Xi_zero, lr]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, lp_add, ih]
    have h1 := kap_pd3_K2 (h.Xi n).lr
    rw [av_lr_Xi h n, sub_zero] at h1
    have h2 : C.lr (C.Xi Z (n + 1)) = C.lp (C.Xi Z (n + 1)) + C.lr (C.Xi Z n) := by
      conv_rhs => rw [← h1]
      rw [lr, Xi_succ, map_neg, map_neg]; ring
    rw [h2]; ring

theorem lp_NS (h : PerT C.P Z) : C.lp (C.NS Z) = Z - C.av Z + C.Ef Z := lp_sum_Xi h _

/-- **(5.12):** `𝓛 𝓑Z = Z + E_f[Z] + E_s[Z]`. -/
theorem lp_Bo (h : PerT C.P Z) : C.lp (C.Bo Z) = Z + C.Ef Z + C.Es Z := by
  rw [Bo, lp_add, lp_NS h, lp_slow (slow_Sl _), Es]; ring

theorem slow_slap (h : Slow F) : Slow (C.slap F) := by
  have two : Slow (2 : Prof) := by
    have : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [this]; exact Slow.const _
  exact (((slow_gm 0 0).mul ((h.pd 1).pd 1)).add ((two.mul (slow_gm 0 1)).mul ((h.pd 2).pd 1))).add
    ((slow_gm 1 1).mul ((h.pd 2).pd 2))

theorem _root_.MHD.SupZ.slap (h : SupZ R F) : SupZ R (C.slap F) :=
  ((((h.pd 1).pd 1).mul_left _).add (((h.pd 2).pd 1).mul_left _)).add (((h.pd 2).pd 2).mul_left _)

/-- `E_s[Z]` is slow. -/
theorem slow_Es (h : PerT C.P Z) : Slow (C.Es Z) := by
  have : (const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 : Prof) = const (((C.ν⁻¹ : ℝ) : ℂ) ^ 2) := (map_pow _ _ _).symm
  rw [Es, this, sub_eq_add_neg]
  exact ((Slow.const _).mul (slow_slap (slow_Sl _))).add (slow_av h).neg

theorem supZ_Es (h : SupZ 1 Z) : SupZ 3 (C.Es Z) :=
  ((supZ_Sl _).slap.mul_left _).sub (h.av.mono (by norm_num))

/-- `E_s[Z]` vanishes if `|z₁|, |z₂| < 2`. -/
theorem Es_eq_zero (h : PerT C.P Z) (hs : SupZ 1 Z) {p : Pt 4} (h1 : |p 1| < 2) (h2 : |p 2| < 2) :
    ⇑(C.Es Z) =ᶠ[𝓝 p] ⇑(0 : Prof) := by
  filter_upwards [slap_Sl (C := C) hs.nav (slow_nav h) h1 h2] with q hq
  have h3 : const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.nav Z = C.av Z := by
    have := ν_mul_inv4 (C := C)
    rw [nav]
    linear_combination C.av Z * (const ((C.ν : ℝ) : ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) + 1) * this
  have h4 : (const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.slap (C.Sl (C.nav Z)) : Prof) q =
      (const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.nav Z : Prof) q := by
    rw [coe_mul, coe_mul, Pi.mul_apply, Pi.mul_apply, hq]
  rw [Es, coe_sub, Pi.sub_apply, h4, h3, sub_self]; rfl

/-! ### Linearity and symmetries -/

theorem lr_add (F K : Prof) : C.lr (F + K) = C.lr F + C.lr K := by
  simp only [lr, lp_add, map_add]; ring
theorem lr_neg (F : Prof) : C.lr (-F) = -C.lr F := by
  simp only [lr, lp_eq, map_neg]; ring
theorem K2_add (F K : Prof) : C.K2 (F + K) = C.K2 F + C.K2 K := by
  rw [K2, In_add, In_add, mul_add]; rfl
theorem K2_neg (F : Prof) : C.K2 (-F) = -C.K2 F := by
  rw [K2, In_neg, In_neg, mul_neg]; rfl

theorem Xi_add (Z Z' : Prof) (i : ℕ) : C.Xi (Z + Z') i = C.Xi Z i + C.Xi Z' i := by
  induction i with
  | zero => exact K2_add _ _
  | succ i ih => rw [Xi_succ, ih, lr_add, K2_add, neg_add]; rfl

theorem NS_add (Z Z' : Prof) : C.NS (Z + Z') = C.NS Z + C.NS Z' := by
  rw [NS, NS, NS, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Xi_add _ _ i

theorem nav_add (Z Z' : Prof) : C.nav (Z + Z') = C.nav Z + C.nav Z' := by
  rw [nav, av_add, mul_add]; rfl

theorem Bo_add (h : SupZ R Z) (h' : SupZ R Z') : C.Bo (Z + Z') = C.Bo Z + C.Bo Z' := by
  rw [Bo, NS_add, nav_add, Sl_add h.nav h'.nav, Bo, Bo]; ring

theorem lr_conj (F : Prof) : C.lr (SF.conj F) = SF.conj (C.lr F) := by
  rw [lr, lp_conj, pd_conj, pd_conj, lr, map_sub, map_mul, conj_ofReal]
theorem K2_conj (F : Prof) : C.K2 (SF.conj F) = SF.conj (C.K2 F) := by
  rw [K2, In_conj, In_conj, K2, map_mul, conj_ofReal]
theorem Xi_conj (Z : Prof) (i : ℕ) : C.Xi (SF.conj Z) i = SF.conj (C.Xi Z i) := by
  induction i with
  | zero => exact K2_conj Z
  | succ i ih => rw [Xi_succ, ih, lr_conj, K2_conj, Xi_succ, map_neg]
theorem NS_conj (Z : Prof) : C.NS (SF.conj Z) = SF.conj (C.NS Z) := by
  rw [NS, NS, map_sum]; exact Finset.sum_congr rfl fun i _ => Xi_conj Z i
theorem nav_conj (Z : Prof) : C.nav (SF.conj Z) = SF.conj (C.nav Z) := by
  rw [nav, nav, av_conj, map_mul, map_pow, conj_const, Complex.conj_ofReal]
theorem Bo_conj (h : SupZ R Z) : C.Bo (SF.conj Z) = SF.conj (C.Bo Z) := by
  rw [Bo, NS_conj, nav_conj, Sl_conj h.nav, Bo, map_add]

theorem rfl4_kap : rfl4 C.kap = C.kap := rfl
theorem rfl4_kapi : rfl4 C.kapi = C.kapi := rfl

theorem lr_rfl4 (F : Prof) : C.lr (rfl4 F) = rfl4 (C.lr F) := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  rw [lr, lp_rfl4, pd_rfl4_ne F h3, map_neg, pd_rfl4_ne _ h3, neg_neg, lr, map_sub, map_mul,
    rfl4_ofReal, rfl4_kap]
theorem K2_rfl4 (h : PerT C.P F) : C.K2 (rfl4 F) = rfl4 (C.K2 F) := by
  rw [K2, In_rfl4 h, In_neg, In_rfl4 h.In, neg_neg, K2, map_mul, rfl4_ofReal, rfl4_kapi]
theorem Xi_rfl4 (h : PerT C.P Z) (i : ℕ) : C.Xi (rfl4 Z) i = rfl4 (C.Xi Z i) := by
  induction i with
  | zero => exact K2_rfl4 h
  | succ i ih => rw [Xi_succ, ih, lr_rfl4, K2_rfl4 (h.Xi i).lr, Xi_succ, map_neg]
theorem NS_rfl4 (h : PerT C.P Z) : C.NS (rfl4 Z) = rfl4 (C.NS Z) := by
  rw [NS, NS, map_sum]; exact Finset.sum_congr rfl fun i _ => Xi_rfl4 h i
theorem nav_rfl4 (h : PerT C.P Z) : C.nav (rfl4 Z) = rfl4 (C.nav Z) := by
  rw [nav, nav, av_rfl4 h, map_mul, map_pow]; rfl
theorem Bo_rfl4 (h : PerT C.P Z) (hs : SupZ R Z) : C.Bo (rfl4 Z) = rfl4 (C.Bo Z) := by
  rw [Bo, NS_rfl4 h, nav_rfl4 h, Sl_rfl4 hs.nav, Bo, map_add]

end Config

/-! ### The size of `𝓑` -/

section Classes

variable {s : ℕ} {J : Config k → Set ℝ} {ς : Weight k 4} {a : ℤ} {Z F : Fam k 4 ℂ}
  (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia)
include hJ

theorem IsO.lr (h : IsO (fr4 J (s + 1)) F (Wt a ς)) :
    IsO (fr4 J (s + 1)) (fun C => C.lr (F C)) (Wt (a - 1) ς) := h.lp_sub hJ

theorem IsO.K2 (h : IsO (fr4 J (s + 1)) F (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J (s + 1)) (fun C => C.K2 (F C)) (Wt a ς) :=
  ((isO_kapi' (s := s + 1) hJ).ofReal).coef_mul ((h.In hς).In hς) (by linarith)

theorem IsO.Xi (h : IsO (fr4 J (s + 1)) Z (Wt a ς)) (hς : ThInd ς) (i : ℕ) :
    IsO (fr4 J (s + 1)) (fun C => C.Xi (Z C) i) (Wt (a - i) ς) := by
  induction i with
  | zero => exact (h.K2 hJ hς).of_eq (by simp)
  | succ i ih => exact (((ih.lr hJ).K2 hJ hς).neg).of_eq (by push_cast; ring)

/-- **Lemma 5.4:** the operator `𝓑_osc` is `O(1)` for weights that do not depend on `θ`. -/
theorem IsO.NS (h : IsO (fr4 J (s + 1)) Z (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J (s + 1)) (fun C => C.NS (Z C)) (Wt a ς) := by
  refine IsO.sum (F := fun i C => C.Xi (Z C) i) h.nonneg fun i _ => ?_
  exact (h.Xi hJ hς i).up (by linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)])

/-- **Lemma 5.4:** the operator `𝓑_osc - κ⁻¹𝖨²` is `O(Λ⁻¹)`. -/
theorem IsO.NS_sub (h : IsO (fr4 J (s + 1)) Z (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J (s + 1)) (fun C => C.NS (Z C) - C.K2 (Z C)) (Wt (a - 1) ς) := by
  have h1 : IsO (fr4 J (s + 1)) (fun C => ∑ i ∈ Finset.range (JJ k), C.Xi (Z C) (i + 1))
      (Wt (a - 1) ς) := by
    refine IsO.sum (F := fun i C => C.Xi (Z C) (i + 1)) (h.lr hJ).nonneg fun i _ => ?_
    exact (h.Xi hJ hς (i + 1)).up (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)])
  refine h1.congr' fun C => ?_
  rw [Config.NS, Finset.sum_range_succ']
  change _ = _ + C.K2 (Z C) - C.K2 (Z C)
  ring

/-- **Lemma 5.4(i):** the operator `E_f` is `O(Λ^{-J-1})`. -/
theorem IsO.Ef (h : IsO (fr4 J (s + 1)) Z (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J (s + 1)) (fun C => C.Ef (Z C)) (Wt (a - JJ k - 1) ς) := (h.Xi hJ hς _).lr hJ

end Classes

end MHD
