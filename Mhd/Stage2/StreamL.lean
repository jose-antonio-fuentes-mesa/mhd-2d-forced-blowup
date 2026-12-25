/-
Section 8.2 of the paper: the size of the operators `d_a^ℓ`, `𝓛^ℓ` in the second stage, and the stream
functions `𝓑^ℓ Z` of the components with wavenumber `ℓ ≠ 0`, (8.8).
-/
import Mhd.Stage2.Ring

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### The operators `d_a^ℓ` -/

section Bounds

variable {a b d : ℤ} {ς ς' ς'' : Weight k 4} {F G : Fam k 4 ℂ}

/-- The constant `iℓκ₀`. -/
def Config.ik (C : Config k) (ℓ : ℤ) : ℂ := Complex.I * ℓ * ((C.k0 : ℝ) : ℂ)

theorem Config.dl_eq (C : Config k) (ℓ : ℤ) (c : Fin 2) (F : Prof) :
    C.dl ℓ c F = C.dd c F + const (C.ik ℓ) * rc (C.pa c) * F := rfl

theorem k0_mem (C : Config k) : kmin ≤ C.k0 ∧ C.k0 ≤ kmax := kap0_mem _

theorem isO_ik {𝓕 : Frame k 4} (ℓ : ℤ) : IsO 𝓕 (fun C => (const (C.ik ℓ) : Prof)) (Wt 0 one1) := by
  refine isO_const_wt ⟨1, ?_⟩
  filter_upwards [ev_const_le_L (k := k) (|(ℓ : ℝ)| * kmax)] with C hC
  rw [zpow_zero, mul_one, pow_one]
  refine le_trans ?_ hC
  rw [Config.ik, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos C.k0_pos, Complex.norm_intCast]
  have := (k0_mem C).2
  gcongr

theorem isO_pa2 (c : Fin 2) : IsO F2 (fun C : Config k => rc (C.pa c)) (Wt 0 one1) :=
  ((isO_pa1 c).toJ2).ofReal

/-- `d₁^ℓ F = ∂_θF + O(Λ^{-149})`. -/
theorem IsO.dl0_sub (h : IsO F2 F (Wt a ς)) (ℓ : ℤ) :
    IsO F2 (fun C => C.dl ℓ 0 (F C) - SF.pd 3 (F C)) (Wt (a - 149) ς) := by
  have hq := qq_ge k
  have e0 : ∀ C : Config k, C.pa 0 - const (if (0 : Fin 2) = 1 then 1 else 0) = C.pa 0 := fun C => by
    rw [ite_eq_right (by decide), map_zero, sub_zero]
  have h1 := ((isO_ya_sub2 (k := k) 0).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 3) (by decide))
    (d := a - 149) (by linarith)
  have h2 := (h.pdz (i := 1) (by decide)).νinv_mul (d := a - 149) (by omega)
  have h3 := ((isO_ik ℓ).coef_mul (((isO_pa_sub2 (k := k) 0).congr' e0).ofReal (𝕜 := ℂ)) (d := -149)
    (by norm_num)).coef_mul h (d := a - 149) (by linarith)
  refine ((h1.add h2).add h3).congr' fun C => ?_
  rw [Config.dl_eq, Config.dd_eq, ite_eq_left rfl, map_sub]
  change (rc (C.ya 0) - const ((1 : ℝ) : ℂ)) * _ + _ * SF.pd 1 (F C) + _ = _ * _ + _ * SF.pd 1 (F C) + _ - _
  rw [Complex.ofReal_one, map_one]; ring

/-- `d₂^ℓ F = iℓκ₀F + O(Λ^{-149})`. -/
theorem IsO.dl1_sub (h : IsO F2 F (Wt a ς)) (ℓ : ℤ) :
    IsO F2 (fun C => C.dl ℓ 1 (F C) - const (C.ik ℓ) * F C) (Wt (a - 149) ς) := by
  have hq := qq_ge k
  have e0 : ∀ C : Config k, C.ya 1 - const (if (1 : Fin 2) = 0 then 1 else 0) = C.ya 1 := fun C => by
    rw [ite_eq_right (by decide), map_zero, sub_zero]
  have h1 := (((isO_ya_sub2 (k := k) 1).congr' e0).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 3) (by decide))
    (d := a - 149) (by linarith)
  have h2 := (h.pdz (i := 2) (by decide)).νinv_mul (d := a - 149) (by omega)
  have h3 := ((isO_ik ℓ).coef_mul ((isO_pa_sub2 (k := k) 1).ofReal (𝕜 := ℂ)) (d := -149)
    (by norm_num)).coef_mul h (d := a - 149) (by linarith)
  refine ((h1.add h2).add h3).congr' fun C => ?_
  rw [Config.dl_eq, Config.dd_eq, ite_eq_left rfl, map_sub]
  change _ * _ + _ * SF.pd 2 (F C) + const (C.ik ℓ) * (rc (C.pa 1) - const ((1 : ℝ) : ℂ)) * F C =
    _ * _ + _ * SF.pd 2 (F C) + const (C.ik ℓ) * rc (C.pa 1) * F C - _
  rw [Complex.ofReal_one, map_one]; ring

theorem IsO.dl (h : IsO F2 F (Wt a ς)) (ℓ : ℤ) (c : Fin 2) : IsO F2 (fun C => C.dl ℓ c (F C)) (Wt a ς) := by
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · exact (((h.dl0_sub ℓ).up (by linarith)).add (h.pdz (i := 3) (by decide))).congr' fun C => by ring
  · exact (((h.dl1_sub ℓ).up (by linarith)).add ((isO_ik ℓ).coef_mul h (by linarith))).congr' fun C => by
      ring

theorem Negl.dl (h : Negl F) (ℓ : ℤ) (c : Fin 2) : Negl (fun C => C.dl ℓ c (F C)) := fun n => (h n).dl ℓ c

/-! ### The operator `𝓛^ℓ - Δ_ℓ` -/

/-- `|ℓ| κ₀`. -/
def Config.al (C : Config k) (ℓ : ℤ) : ℝ := |(ℓ : ℝ)| * C.k0

theorem al_ge {ℓ : ℤ} (hℓ : ℓ ≠ 0) (C : Config k) : c1 ≤ C.al ℓ := by
  have h1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hℓ
  have h2 := (k0_mem C).1
  have h3 := C.k0_pos
  rw [Config.al, c1]
  calc kmin ≤ C.k0 := h2
    _ ≤ |(ℓ : ℝ)| * C.k0 := le_mul_of_one_le_left h3.le h1

theorem al_pos {ℓ : ℤ} (hℓ : ℓ ≠ 0) (C : Config k) : 0 < C.al ℓ := c1_pos.trans_le (al_ge hℓ C)

theorem ik_sq (C : Config k) (ℓ : ℤ) : C.ik ℓ * C.ik ℓ = -((C.al ℓ ^ 2 : ℝ) : ℂ) := by
  have h : C.al ℓ ^ 2 = (ℓ : ℝ) ^ 2 * C.k0 ^ 2 := by rw [Config.al, mul_pow, sq_abs]
  rw [h, Config.ik]
  push_cast
  linear_combination ((ℓ : ℂ) ^ 2 * (C.k0 : ℂ) ^ 2) * Complex.I_mul_I

/-- `𝓛^ℓ_r = 𝓛^ℓ - Δ_ℓ`, `Δ_ℓ = ∂_θ² - ℓ²κ₀²`. -/
def Config.lrl (C : Config k) (ℓ : ℤ) (F : Prof) : Prof :=
  C.lpl ℓ F - (pd 3 (pd 3 F) - const ((C.al ℓ ^ 2 : ℝ) : ℂ) * F)

/-- **`𝓛^ℓ_r = O(Λ^{-149})`** in the second stage. -/
theorem IsO.lrl (h : IsO F2 F (Wt a ς)) (ℓ : ℤ) : IsO F2 (fun C => C.lrl ℓ (F C)) (Wt (a - 149) ς) := by
  have g0 := (isO_gm_sub (k := k) 0 0).ofReal (𝕜 := ℂ)
  have g1 := (isO_gm_sub (k := k) 0 1).ofReal (𝕜 := ℂ)
  have g2 := (isO_gm_sub (k := k) 1 1).ofReal (𝕜 := ℂ)
  have t1 := g0.coef_mul ((h.dl ℓ 0).dl ℓ 0) (d := a - 149) (by linarith)
  have t2 := ((h.dl0_sub ℓ).dl ℓ 0).add ((h.pdz (i := 3) (by decide)).dl0_sub ℓ)
  have t3 := ((isO_numeral (2 : ℂ)).coef_mul g1 (d := -149) (by norm_num)).coef_mul ((h.dl ℓ 1).dl ℓ 0)
    (d := a - 149) (by linarith)
  have t4 := g2.coef_mul ((h.dl ℓ 1).dl ℓ 1) (d := a - 149) (by linarith)
  have t5 := ((h.dl1_sub ℓ).dl ℓ 1).add ((isO_ik ℓ).coef_mul (h.dl1_sub ℓ) (d := a - 149) (by linarith))
  refine ((((t1.add t2).add t3).add t4).add t5).congr' fun C => ?_
  have e2 : (const (2 : ℂ) : Prof) = 2 := map_ofNat const 2
  have hik := congrArg (const : ℂ → Prof) (ik_sq C ℓ)
  rw [map_mul, map_neg] at hik
  have hsub : ∀ c F G, C.dl ℓ c (F - G) = C.dl ℓ c F - C.dl ℓ c G := fun c F G => by
    simp only [Config.dl_eq, map_sub]; ring
  have hcm : ∀ (z : ℂ) F, C.dl ℓ 1 (const z * F) = const z * C.dl ℓ 1 F := fun z F => by
    simp only [Config.dl_eq, Config.dd_eq, pd_mul, pd_const]; ring
  have r1 : (rc (const 1) : Prof) = 1 := by rw [map_one]; exact map_one _
  have r0 : (rc (const 0) : Prof) = 0 := by rw [map_zero]; exact map_zero _
  rw [e2, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, map_sub, map_sub, map_sub, hsub, hsub,
    hcm, Config.lrl, Config.lpl]
  change (rc (C.gm 0 0) - rc (const 1)) * _ + _ + 2 * (rc (C.gm 0 1) - rc (const 0)) * _ +
    (rc (C.gm 1 1) - rc (const 1)) * _ + _ = _
  rw [r1, r0]
  linear_combination (-(F C)) * hik

/-! ### The stream functions -/

/-- The functions `Ξ_i` of (8.8). -/
def Config.Xl (C : Config k) (ℓ : ℤ) (Z : Prof) : ℕ → Prof
  | 0 => C.Dp (C.al ℓ) Z
  | i + 1 => -C.Dp (C.al ℓ) (C.lrl ℓ (C.Xl ℓ Z i))

theorem Config.Xl_zero (C : Config k) (ℓ : ℤ) (Z : Prof) : C.Xl ℓ Z 0 = C.Dp (C.al ℓ) Z := rfl
theorem Config.Xl_succ (C : Config k) (ℓ : ℤ) (Z : Prof) (i : ℕ) :
    C.Xl ℓ Z (i + 1) = -C.Dp (C.al ℓ) (C.lrl ℓ (C.Xl ℓ Z i)) := rfl

/-- **The stream function `𝓑^ℓ Z`**, (8.8). -/
def Config.Bl (C : Config k) (ℓ : ℤ) (Z : Prof) : Prof :=
  if ℓ = 0 then C.Bo Z else ∑ i ∈ Finset.range (JJ k + 1), C.Xl ℓ Z i

/-- The fast error. -/
def Config.El (C : Config k) (ℓ : ℤ) (Z : Prof) : Prof := if ℓ = 0 then C.Ef Z else C.lrl ℓ (C.Xl ℓ Z (JJ k))
/-- The slow error. -/
def Config.Esl (C : Config k) (ℓ : ℤ) (Z : Prof) : Prof := if ℓ = 0 then C.Es Z else 0

theorem _root_.MHD.PerT.lpl {C : Config k} {P : ℝ} {F : Prof} (h : PerT P F) (ℓ : ℤ) : PerT P (C.lpl ℓ F) := by
  have two : Slow (2 : Prof) := by
    have : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [this]; exact Slow.const _
  exact (((Config.slow_gm 0 0).perT.mul ((h.dl ℓ 0).dl ℓ 0)).add
    ((two.mul (Config.slow_gm 0 1)).perT.mul ((h.dl ℓ 1).dl ℓ 0))).add
    ((Config.slow_gm 1 1).perT.mul ((h.dl ℓ 1).dl ℓ 1))

theorem _root_.MHD.PerT.lrl {C : Config k} {P : ℝ} {F : Prof} (h : PerT P F) (ℓ : ℤ) : PerT P (C.lrl ℓ F) :=
  (h.lpl ℓ).sub (((h.pd 3).pd 3).sub ((Slow.const _).perT.mul h))

theorem _root_.MHD.PerT.Xl {C : Config k} {P : ℝ} {Z : Prof} (h : PerT P Z) (ℓ : ℤ) (i : ℕ) :
    PerT P (C.Xl ℓ Z i) := by
  induction i with
  | zero => exact h.Dp
  | succ i ih => exact (ih.lrl ℓ).Dp.neg

theorem _root_.MHD.PerT.Bl {C : Config k} {Z : Prof} (h : PerT C.P Z) (ℓ : ℤ) : PerT C.P (C.Bl ℓ Z) := by
  rw [Config.Bl]
  split_ifs
  · exact h.Bo
  · exact PerT.sum fun i _ => h.Xl ℓ i

theorem _root_.MHD.SupZ.dl {C : Config k} {R : ℝ} {F : Prof} (h : SupZ R F) (ℓ : ℤ) (c : Fin 2) :
    SupZ R (C.dl ℓ c F) := (h.dd c).add (h.mul_left _)
theorem _root_.MHD.SupZ.lpl {C : Config k} {R : ℝ} {F : Prof} (h : SupZ R F) (ℓ : ℤ) : SupZ R (C.lpl ℓ F) :=
  ((((h.dl ℓ 0).dl ℓ 0).mul_left _).add (((h.dl ℓ 1).dl ℓ 0).mul_left _)).add
    (((h.dl ℓ 1).dl ℓ 1).mul_left _)
theorem _root_.MHD.SupZ.lrl {C : Config k} {R : ℝ} {F : Prof} (h : SupZ R F) (ℓ : ℤ) : SupZ R (C.lrl ℓ F) :=
  (h.lpl ℓ).sub (((h.pd 3).pd 3).sub (h.mul_left _))
theorem _root_.MHD.SupZ.Xl {C : Config k} {R : ℝ} {Z : Prof} (h : SupZ R Z) (ℓ : ℤ) (i : ℕ) :
    SupZ R (C.Xl ℓ Z i) := by
  induction i with
  | zero => exact h.Dp
  | succ i ih => exact (ih.lrl ℓ).Dp.neg
theorem _root_.MHD.SupZ.Bl {C : Config k} {R : ℝ} {Z : Prof} (h : SupZ R Z) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    SupZ R (C.Bl ℓ Z) := by
  rw [Config.Bl, ite_eq_right hℓ]; exact SupZ.sum fun i _ => h.Xl ℓ i

theorem Config.dl_neg (C : Config k) (ℓ : ℤ) (c : Fin 2) (F : Prof) : C.dl ℓ c (-F) = -C.dl ℓ c F := by
  simp only [Config.dl_eq, map_neg]; ring
theorem Config.lpl_add (C : Config k) (ℓ : ℤ) (F G : Prof) : C.lpl ℓ (F + G) = C.lpl ℓ F + C.lpl ℓ G := by
  simp only [Config.lpl, Config.dl_add]; ring
theorem Config.lpl_neg (C : Config k) (ℓ : ℤ) (F : Prof) : C.lpl ℓ (-F) = -C.lpl ℓ F := by
  simp only [Config.lpl, Config.dl_neg]; ring

/-- The telescoping sum. -/
theorem Config.lpl_sum_Xl {C : Config k} {ℓ : ℤ} (hℓ : ℓ ≠ 0) {Z : Prof} (h : PerT C.P Z) (n : ℕ) :
    C.lpl ℓ (∑ i ∈ Finset.range (n + 1), C.Xl ℓ Z i) = Z + C.lrl ℓ (C.Xl ℓ Z n) := by
  have ha := al_pos hℓ C
  induction n with
  | zero =>
    have h1 := Config.pd3_pd3_Dp ha h
    rw [Finset.sum_range_one, Xl_zero, Config.lrl, h1]; ring
  | succ n ih =>
    have h1 := Config.pd3_pd3_Dp ha ((h.Xl (C := C) ℓ n).lrl (C := C) ℓ)
    have h2 : C.lrl ℓ (C.Xl ℓ Z (n + 1)) = C.lpl ℓ (C.Xl ℓ Z (n + 1)) + C.lrl ℓ (C.Xl ℓ Z n) := by
      have e : C.lrl ℓ (C.Xl ℓ Z (n + 1)) = C.lpl ℓ (C.Xl ℓ Z (n + 1)) - (pd 3 (pd 3 (C.Xl ℓ Z (n + 1))) -
        const ((C.al ℓ ^ 2 : ℝ) : ℂ) * C.Xl ℓ Z (n + 1)) := rfl
      have e3 : pd 3 (pd 3 (C.Xl ℓ Z (n + 1))) = -(C.lrl ℓ (C.Xl ℓ Z n) +
        const ((C.al ℓ ^ 2 : ℝ) : ℂ) * C.Dp (C.al ℓ) (C.lrl ℓ (C.Xl ℓ Z n))) := by
        rw [Xl_succ, map_neg, map_neg, h1]
      rw [e, e3, Xl_succ]; ring
    rw [Finset.sum_range_succ, lpl_add, ih, h2]; ring

/-- **`𝓛^ℓ 𝓑^ℓ Z = Z + (fast error) + (slow error)`.** -/
theorem Config.lpl_Bl (C : Config k) (ℓ : ℤ) {Z : Prof} (h : PerT C.P Z) :
    C.lpl ℓ (C.Bl ℓ Z) = Z + C.El ℓ Z + C.Esl ℓ Z := by
  rw [Bl, El, Esl]
  split_ifs with hℓ
  · rw [hℓ, lpl_wave0, lp_Bo h]
  · rw [lpl_sum_Xl hℓ h, add_zero]

/-- The functions `Ξ_i` gain powers of `Λ`. -/
theorem IsO.Xl_wd {Z : Fam k 4 ℂ} (h : IsO F2 Z (Wt a wd)) {ℓ : ℤ} (hℓ : ℓ ≠ 0) (i : ℕ) :
    IsO F2 (fun C => C.Xl ℓ (Z C) i) (Wt (a - 149 * i) wd) := by
  induction i with
  | zero => exact (h.Dp_wd (al_ge hℓ)).of_eq (by simp)
  | succ i ih => exact ((ih.lrl ℓ).Dp_wd (al_ge hℓ)).neg.of_eq (by push_cast; ring)

/-- `𝓑^ℓ = O(1)` for the weight `e^{-c₁ dist(θ, Pℤ)}`. -/
theorem IsO.Bl_wd {Z : Fam k 4 ℂ} (h : IsO F2 Z (Wt a wd)) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    IsO F2 (fun C => C.Bl ℓ (Z C)) (Wt a wd) := by
  have h1 : IsO F2 (fun C => ∑ i ∈ Finset.range (JJ k + 1), C.Xl ℓ (Z C) i) (Wt a wd) :=
    IsO.sum (F := fun i C => C.Xl ℓ (Z C) i) h.nonneg fun i _ =>
      (h.Xl_wd hℓ i).up (by linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)])
  exact h1.congr' fun C => by rw [Config.Bl, ite_eq_right hℓ]

/-- `𝓑^ℓ - 𝖣_ℓ = O(Λ^{-149})`. -/
theorem IsO.Bl_sub {Z : Fam k 4 ℂ} (h : IsO F2 Z (Wt a wd)) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    IsO F2 (fun C => C.Bl ℓ (Z C) - C.Dp (C.al ℓ) (Z C)) (Wt (a - 149) wd) := by
  have h1 : IsO F2 (fun C => ∑ i ∈ Finset.range (JJ k), C.Xl ℓ (Z C) (i + 1)) (Wt (a - 149) wd) :=
    IsO.sum (F := fun i C => C.Xl ℓ (Z C) (i + 1)) (h.lrl ℓ).nonneg fun i _ =>
      (h.Xl_wd hℓ (i + 1)).up (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)])
  refine h1.congr' fun C => ?_
  rw [Config.Bl, ite_eq_right hℓ, Finset.sum_range_succ', Config.Xl_zero]; ring

/-- The fast error of `𝓑^ℓ`. -/
theorem IsO.El_wd {Z : Fam k 4 ℂ} (h : IsO F2 Z (Wt a wd)) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    IsO F2 (fun C => C.El ℓ (Z C)) (Wt (a - JJ k - 1) wd) := by
  refine (((h.Xl_wd hℓ (JJ k)).lrl ℓ).up ?_).congr' fun C => by rw [Config.El, ite_eq_right hℓ]
  have : (0 : ℤ) ≤ JJ k := Nat.cast_nonneg _
  linarith

end Bounds

/-! ### Linearity and symmetries -/

namespace Config

variable {C : Config k}

theorem lrl_add (ℓ : ℤ) (F G : Prof) : C.lrl ℓ (F + G) = C.lrl ℓ F + C.lrl ℓ G := by
  simp only [lrl, lpl_add, map_add]; ring

theorem Xl_add (ℓ : ℤ) (Z Z' : Prof) (i : ℕ) : C.Xl ℓ (Z + Z') i = C.Xl ℓ Z i + C.Xl ℓ Z' i := by
  induction i with
  | zero => exact Dp_add _ _ _
  | succ i ih => rw [Xl_succ, ih, lrl_add, Dp_add, neg_add]; rfl

theorem Bl_add {R : ℝ} {Z Z' : Prof} (h : SupZ R Z) (h' : SupZ R Z') (ℓ : ℤ) :
    C.Bl ℓ (Z + Z') = C.Bl ℓ Z + C.Bl ℓ Z' := by
  rw [Bl, Bl, Bl]
  split_ifs
  · exact Bo_add h h'
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Xl_add _ _ _ i

theorem Bo_zero : C.Bo 0 = 0 := by
  have h := Bo_add (C := C) (SupZ.zero (R := 1)) SupZ.zero
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem Bl_zero (ℓ : ℤ) : C.Bl ℓ 0 = 0 := by
  have h := Bl_add (C := C) (SupZ.zero (R := 1)) SupZ.zero ℓ
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem al_neg (ℓ : ℤ) : C.al (-ℓ) = C.al ℓ := by rw [al, al, Int.cast_neg, abs_neg]

theorem ik_conj (ℓ : ℤ) : (starRingEnd ℂ) (C.ik ℓ) = C.ik (-ℓ) := by
  rw [ik, ik, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have : (starRingEnd ℂ) (ℓ : ℂ) = ℓ := map_intCast (starRingEnd ℂ) ℓ
  rw [this]; push_cast; ring

/-- Complex conjugation changes the sign of `ℓ`. -/
theorem dl_conj (ℓ : ℤ) (c : Fin 2) (F : Prof) : C.dl (-ℓ) c (SF.conj F) = SF.conj (C.dl ℓ c F) := by
  have h : SF.conj (const (C.ik ℓ) : Prof) = const (C.ik (-ℓ)) := by rw [conj_const, ik_conj]
  rw [dl_eq, dl_eq, map_add, map_mul, map_mul, h, conj_ofReal, dd_conj]

theorem lpl_conj (ℓ : ℤ) (F : Prof) : C.lpl (-ℓ) (SF.conj F) = SF.conj (C.lpl ℓ F) := by
  have e2 : SF.conj (2 : Prof) = 2 := map_ofNat _ 2
  simp only [lpl, dl_conj, map_add, map_mul, conj_ofReal, e2]

theorem lrl_conj (ℓ : ℤ) (F : Prof) : C.lrl (-ℓ) (SF.conj F) = SF.conj (C.lrl ℓ F) := by
  rw [lrl, lrl, lpl_conj, al_neg, pd_conj, pd_conj, map_sub, map_sub, map_mul, conj_const,
    Complex.conj_ofReal]

theorem Xl_conj (ℓ : ℤ) (Z : Prof) (i : ℕ) : C.Xl (-ℓ) (SF.conj Z) i = SF.conj (C.Xl ℓ Z i) := by
  induction i with
  | zero => rw [Xl_zero, Xl_zero, al_neg, Dp_conj]
  | succ i ih => rw [Xl_succ, ih, lrl_conj, al_neg, Dp_conj, Xl_succ, map_neg]

theorem Bl_conj {R : ℝ} {Z : Prof} (h : SupZ R Z) (ℓ : ℤ) : C.Bl (-ℓ) (SF.conj Z) = SF.conj (C.Bl ℓ Z) := by
  rw [Bl, Bl]
  by_cases hℓ : ℓ = 0
  · rw [ite_eq_left hℓ, ite_eq_left (by omega), Bo_conj h]
  · rw [ite_eq_right hℓ, ite_eq_right (by omega), map_sum]
    exact Finset.sum_congr rfl fun i _ => Xl_conj _ _ i

/-- The reflection `(z, θ) ↦ (-z, -θ)` also changes the sign of `ℓ`. -/
theorem dl_rfl4 (ℓ : ℤ) (c : Fin 2) (F : Prof) : C.dl (-ℓ) c (rfl4 F) = -rfl4 (C.dl ℓ c F) := by
  have h : rfl4 (const (C.ik ℓ) : Prof) = const (C.ik ℓ) := rfl
  have h2 : (const (C.ik (-ℓ)) : Prof) = -const (C.ik ℓ) := by
    rw [← map_neg]; congr 1; rw [ik, ik]; push_cast; ring
  rw [dl_eq, dl_eq, map_add, map_mul, map_mul, h, rfl4_ofReal, C.rfl4_pa, dd_rfl4, h2]; ring

theorem lpl_rfl4 (ℓ : ℤ) (F : Prof) : C.lpl (-ℓ) (rfl4 F) = rfl4 (C.lpl ℓ F) := by
  have e2 : rfl4 (2 : Prof) = 2 := map_ofNat _ 2
  simp only [lpl, dl_rfl4, dl_neg, map_add, map_mul, e2, rfl4_ofReal, rfl4_gm, neg_neg]

theorem lrl_rfl4 (ℓ : ℤ) (F : Prof) : C.lrl (-ℓ) (rfl4 F) = rfl4 (C.lrl ℓ F) := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have hc : ∀ c : ℂ, rfl4 (const c : Prof) = const c := fun _ => rfl
  rw [lrl, lrl, lpl_rfl4, al_neg, pd_rfl4_ne F h3, map_neg, pd_rfl4_ne _ h3, neg_neg, map_sub, map_sub,
    map_mul, hc]

theorem Xl_rfl4 (ℓ : ℤ) {Z : Prof} (h : PerT C.P Z) (i : ℕ) : C.Xl (-ℓ) (rfl4 Z) i = rfl4 (C.Xl ℓ Z i) := by
  induction i with
  | zero => rw [Xl_zero, Xl_zero, al_neg, Dp_rfl4 _ h]
  | succ i ih => rw [Xl_succ, ih, lrl_rfl4, al_neg, Dp_rfl4 _ ((h.Xl ℓ i).lrl ℓ), Xl_succ, map_neg]

theorem Bl_rfl4 {R : ℝ} {Z : Prof} (h : PerT C.P Z) (hs : SupZ R Z) (ℓ : ℤ) :
    C.Bl (-ℓ) (rfl4 Z) = rfl4 (C.Bl ℓ Z) := by
  rw [Bl, Bl]
  by_cases hℓ : ℓ = 0
  · rw [ite_eq_left hℓ, ite_eq_left (by omega), Bo_rfl4 h hs]
  · rw [ite_eq_right hℓ, ite_eq_right (by omega), map_sum]
    exact Finset.sum_congr rfl fun i _ => Xl_rfl4 _ h i

end Config

end MHD
