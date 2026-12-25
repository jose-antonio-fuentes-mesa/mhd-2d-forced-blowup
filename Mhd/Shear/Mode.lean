/-
The unstable wavenumber `κ₀(μ)` and the lower bounds of the Wronskian (in the place of Lemmas 7.2 and 7.3).

Instead of the spectral projections of the paper we use the Jost solutions: `κ₀(μ)` is a zero of the
Wronskian `F(κ, μ) = Re(conj y(0) y'(0))`, and the sign of the second order term, `c₂ > 0`, is replaced by
exact inequalities based on `im_nonneg`.
-/
import Mhd.Shear.Hardy

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- Half of the Wronskian of the two Jost solutions. -/
def Fw (κ μ : ℝ) : ℝ := ((starRingEnd ℂ) (Jo κ μ 0) * d1 (Jo κ μ) 0).re

theorem Fw_zero (κ : ℝ) : Fw κ 0 = Jr κ 0 * d1 (Jr κ) 0 := by
  rw [Fw, ← Jr_eq, ← d1_Jr_eq, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Lipschitz dependence of the Wronskian. -/
theorem exists_Fw_lip (K : ℝ) (hK : 0 ≤ K) : ∃ A : ℝ, 0 < A ∧ ∀ κ κ' μ μ' : ℝ, |κ| ≤ K → |κ'| ≤ K →
    |μ| ≤ 1 → |μ'| ≤ 1 → |Fw κ μ - Fw κ' μ'| ≤ A * (|κ - κ'| + |μ - μ'|) := by
  obtain ⟨A, hA1, hA, hL⟩ := exists_Jo_bounds K hK
  refine ⟨2 * A * A, by positivity, fun κ κ' μ μ' h1 h2 h3 h4 => ?_⟩
  have h0 : |(0 : ℝ)| ≤ 4 := by norm_num
  obtain ⟨a1, a2⟩ := hA κ μ 0 h1 h3 h0
  obtain ⟨b1, b2⟩ := hA κ' μ' 0 h2 h4 h0
  obtain ⟨d1', d2'⟩ := hL κ κ' μ μ' 0 h1 h2 h3 h4 h0
  set d := |κ - κ'| + |μ - μ'|
  have hd : 0 ≤ d := by positivity
  have e : Fw κ μ - Fw κ' μ' = ((starRingEnd ℂ) (Jo κ μ 0 - Jo κ' μ' 0) * d1 (Jo κ μ) 0 +
      (starRingEnd ℂ) (Jo κ' μ' 0) * (d1 (Jo κ μ) 0 - d1 (Jo κ' μ') 0)).re := by
    rw [Fw, Fw, ← Complex.sub_re, map_sub]; congr 1; ring
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  calc _ ≤ (A * d) * A + A * (A * d) := by gcongr
    _ = _ := by ring

/-- The range of the wavenumbers. -/
def kmin : ℝ := 3 / 4 * kappac
def kmax : ℝ := 5 / 4 * kappac
theorem kmin_pos : 0 < kmin := by have := kappac_pos; rw [kmin]; linarith
theorem kmin_lt : kmin < kappac := by have := kappac_pos; rw [kmin]; linarith
theorem lt_kmax : kappac < kmax := by have := kappac_pos; rw [kmax]; linarith
theorem kmin_le_kmax : kmin ≤ kmax := kmin_lt.le.trans lt_kmax.le

/-- **Existence of the unstable wavenumber.** -/
theorem exists_kap0 : ∃ μ₁ : ℝ, 0 < μ₁ ∧ μ₁ ≤ 1 ∧ ∀ μ : ℝ, |μ| ≤ μ₁ → ∃ κ ∈ Icc kmin kmax, Fw κ μ = 0 := by
  obtain ⟨A, hA, hL⟩ := exists_Fw_lip kmax (kmin_pos.le.trans kmin_le_kmax)
  have h1 : 0 < Fw kmin 0 := by
    rw [Fw_zero]
    exact mul_pos (Jr_pos kmin_pos le_rfl (by norm_num)) (d1_Jr_pos kmin_pos kmin_lt)
  have h2 : Fw kmax 0 < 0 := by
    rw [Fw_zero]
    exact mul_neg_of_pos_of_neg (Jr_pos (kmin_pos.trans_le kmin_le_kmax) le_rfl (by norm_num))
      (d1_Jr_neg lt_kmax)
  set m := min (Fw kmin 0) (-Fw kmax 0) with hm
  have hm0 : 0 < m := lt_min h1 (by linarith)
  refine ⟨min 1 (m / (2 * A)), lt_min one_pos (by positivity), min_le_left _ _, fun μ hμ => ?_⟩
  have hμ1 : |μ| ≤ 1 := hμ.trans (min_le_left _ _)
  have hμ2 : A * |μ| ≤ m / 2 := by
    calc A * |μ| ≤ A * (m / (2 * A)) := by gcongr; exact hμ.trans (min_le_right _ _)
      _ = m / 2 := by field_simp
  have hk0 : 0 ≤ kmin := kmin_pos.le
  have hab : ∀ κ ∈ Icc kmin kmax, |κ| ≤ kmax := fun κ hκ => by
    rw [abs_of_nonneg (hk0.trans hκ.1)]; exact hκ.2
  have key : ∀ κ ∈ Icc kmin kmax, |Fw κ μ - Fw κ 0| ≤ m / 2 := fun κ hκ => by
    have := hL κ κ μ 0 (hab κ hκ) (hab κ hκ) hμ1 (by norm_num)
    rw [sub_self, abs_zero, zero_add, sub_zero] at this
    exact this.trans hμ2
  have e1 := abs_le.1 (key kmin ⟨le_rfl, kmin_le_kmax⟩)
  have e2 := abs_le.1 (key kmax ⟨kmin_le_kmax, le_rfl⟩)
  have hc : ContinuousOn (fun κ => Fw κ μ) (Icc kmin kmax) := by
    refine LipschitzOnWith.continuousOn (K := A.toNNReal) (LipschitzOnWith.of_dist_le_mul ?_)
    intro κ hκ κ' hκ'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hA.le]
    have := hL κ κ' μ μ (hab κ hκ) (hab κ' hκ') hμ1 hμ1
    rwa [sub_self, abs_zero, add_zero] at this
  have h0m : (0 : ℝ) ∈ Icc (Fw kmax μ) (Fw kmin μ) :=
    ⟨by linarith [min_le_right (Fw kmin 0) (-Fw kmax 0)], by linarith [min_le_left (Fw kmin 0) (-Fw kmax 0)]⟩
  obtain ⟨κ, hκ, hκ0⟩ := intermediate_value_Icc' kmin_le_kmax hc h0m
  exact ⟨κ, hκ, hκ0⟩

open Classical in
/-- **The unstable wavenumber** `κ₀(μ)`. -/
def kap0 (μ : ℝ) : ℝ := if h : ∃ κ ∈ Icc kmin kmax, Fw κ μ = 0 then h.choose else kappac

theorem kap0_mem (μ : ℝ) : kap0 μ ∈ Icc kmin kmax := by
  classical
  rw [kap0]
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨kmin_lt.le, lt_kmax.le⟩

theorem kap0_pos (μ : ℝ) : 0 < kap0 μ := kmin_pos.trans_le (kap0_mem μ).1

theorem Fw_kap0 {μ : ℝ} (h : ∃ κ ∈ Icc kmin kmax, Fw κ μ = 0) : Fw (kap0 μ) μ = 0 := by
  classical
  rw [kap0, dite_eq_left h]; exact h.choose_spec.2

/-! ### The normalised solutions -/

/-- The Jost solution divided by its value at the origin. -/
def yn (κ μ : ℝ) : SF ℝ ℂ := const (Jo κ μ 0)⁻¹ * Jo κ μ

theorem yn_apply (κ μ θ : ℝ) : yn κ μ θ = (Jo κ μ 0)⁻¹ * Jo κ μ θ := rfl

theorem d1_const_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (f : SF ℝ 𝕜) : d1 (const c * f) = const c * d1 f := by
  rw [d1, D_mul, D_const, mul_zero, add_zero]

theorem d1_yn (κ μ θ : ℝ) : d1 (yn κ μ) θ = (Jo κ μ 0)⁻¹ * d1 (Jo κ μ) θ := by
  rw [yn, d1_const_mul]; rfl

theorem yn_ode (κ μ : ℝ) : d1 (d1 (yn κ μ)) = qJ κ μ * yn κ μ := by
  rw [yn, d1_const_mul, d1_const_mul, Jo_ode]; ring

theorem yn_zero {κ μ : ℝ} (h : Jo κ μ 0 ≠ 0) : yn κ μ 0 = 1 := by rw [yn_apply, inv_mul_cancel₀ h]

theorem d1_yn_three (κ μ : ℝ) : d1 (yn κ μ) 3 = ((-κ : ℝ) : ℂ) * yn κ μ 3 := by
  rw [d1_yn, yn_apply, d1_Jo_three, Jo_three]; ring

theorem re_d1_yn_zero {κ μ : ℝ} (h : Jo κ μ 0 ≠ 0) :
    (d1 (yn κ μ) 0).re = Fw κ μ / Complex.normSq (Jo κ μ 0) := by
  have hn : Complex.normSq (Jo κ μ 0) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  rw [d1_yn, Complex.inv_def, Fw, mul_assoc, mul_comm (((Complex.normSq (Jo κ μ 0))⁻¹ : ℝ) : ℂ),
    ← mul_assoc, mul_comm _ (((Complex.normSq (Jo κ μ 0))⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]
  field_simp

/-- Uniform properties of the normalised solutions, for `κ ∈ [κ_min, K]` and small `μ`. -/
structure YnBounds (K A c μ₂ : ℝ) : Prop where
  A_ge : 1 ≤ A
  c_pos : 0 < c
  μ_pos : 0 < μ₂
  μ_le : μ₂ ≤ 1
  ne : ∀ κ μ, kmin ≤ κ → κ ≤ K → |μ| ≤ μ₂ → c ≤ ‖Jo κ μ 0‖
  bound : ∀ κ μ θ, kmin ≤ κ → κ ≤ K → |μ| ≤ μ₂ → |θ| ≤ 4 → ‖yn κ μ θ‖ ≤ A ∧ ‖d1 (yn κ μ) θ‖ ≤ A
  lip : ∀ κ μ μ' θ, kmin ≤ κ → κ ≤ K → |μ| ≤ μ₂ → |μ'| ≤ μ₂ → |θ| ≤ 4 →
    ‖yn κ μ θ - yn κ μ' θ‖ ≤ A * |μ - μ'|
  im : ∀ κ μ θ, kmin ≤ κ → κ ≤ K → |μ| ≤ μ₂ → |θ| ≤ 4 → |(yn κ μ θ).im| ≤ A * |μ|
  re : ∀ κ μ θ, kmin ≤ κ → κ ≤ K → |μ| ≤ μ₂ → 2 ≤ θ → θ ≤ 3 → c ≤ (yn κ μ θ).re

theorem exists_YnBounds (K : ℝ) (hK : kmin ≤ K) : ∃ A c μ₂ : ℝ, YnBounds K A c μ₂ := by
  have hk := kmin_pos
  obtain ⟨A₀, hA1, hA, hL⟩ := exists_Jo_bounds K (hk.le.trans hK)
  have hA0 : 0 < A₀ := by linarith
  have h0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have hab : ∀ κ, kmin ≤ κ → κ ≤ K → |κ| ≤ K := fun κ h1 h2 => by rwa [abs_of_nonneg (hk.le.trans h1)]
  -- the value at the origin
  set m₁ := min 1 (kmin / A₀) with hm₁
  have hm₁0 : 0 < m₁ := lt_min one_pos (by positivity)
  have hJ0 : ∀ κ μ, kmin ≤ κ → κ ≤ K → |μ| ≤ m₁ → kmin ≤ ‖Jo κ μ 0‖ := by
    intro κ μ h1 h2 h3
    have a1 := (hL κ κ μ 0 0 (hab κ h1 h2) (hab κ h1 h2) (h3.trans (min_le_left _ _)) (by norm_num) h0).1
    rw [sub_self, abs_zero, zero_add, sub_zero] at a1
    have a2 : A₀ * |μ| ≤ kmin := by
      calc A₀ * |μ| ≤ A₀ * (kmin / A₀) := by gcongr; exact h3.trans (min_le_right _ _)
        _ = kmin := by field_simp
    have a3 : 2 * κ ≤ ‖Jo κ 0 0‖ := by
      rw [← Jr_eq, Complex.norm_real, Real.norm_eq_abs]
      exact (Jr_zero_ge (hk.trans_le h1)).trans (le_abs_self _)
    have a4 := norm_sub_norm_le (Jo κ 0 0) (Jo κ μ 0)
    rw [norm_sub_rev] at a4
    linarith
  have hinv : ∀ κ μ, kmin ≤ κ → κ ≤ K → |μ| ≤ m₁ → ‖(Jo κ μ 0)⁻¹‖ ≤ kmin⁻¹ := fun κ μ h1 h2 h3 => by
    rw [norm_inv]; exact inv_anti₀ hk (hJ0 κ μ h1 h2 h3)
  set A := 1 + kmin⁻¹ * A₀ + (kmin⁻¹ * A₀ + kmin⁻¹ * kmin⁻¹ * A₀ * A₀) with hAdef
  have hki : 0 < kmin⁻¹ := inv_pos.2 hk
  have hAge : 1 ≤ A := by
    have : 0 ≤ kmin⁻¹ * A₀ + (kmin⁻¹ * A₀ + kmin⁻¹ * kmin⁻¹ * A₀ * A₀) := by positivity
    linarith
  have hlip : ∀ κ μ μ' θ, kmin ≤ κ → κ ≤ K → |μ| ≤ m₁ → |μ'| ≤ m₁ → |θ| ≤ 4 →
      ‖yn κ μ θ - yn κ μ' θ‖ ≤ A * |μ - μ'| := by
    intro κ μ μ' θ h1 h2 h3 h4 hθ
    have l1 : |μ| ≤ 1 := h3.trans (min_le_left _ _)
    have l2 : |μ'| ≤ 1 := h4.trans (min_le_left _ _)
    have a1 := (hL κ κ μ μ' θ (hab κ h1 h2) (hab κ h1 h2) l1 l2 hθ).1
    have a2 := (hL κ κ μ' μ 0 (hab κ h1 h2) (hab κ h1 h2) l2 l1 h0).1
    rw [sub_self, abs_zero, zero_add] at a1 a2
    rw [abs_sub_comm μ' μ] at a2
    have a3 := (hA κ μ' θ (hab κ h1 h2) l2 hθ).1
    have n1 : Jo κ μ 0 ≠ 0 := fun h => by
      have := hJ0 κ μ h1 h2 h3; rw [h, norm_zero] at this; linarith
    have n2 : Jo κ μ' 0 ≠ 0 := fun h => by
      have := hJ0 κ μ' h1 h2 h4; rw [h, norm_zero] at this; linarith
    have e : yn κ μ θ - yn κ μ' θ = (Jo κ μ 0)⁻¹ * (Jo κ μ θ - Jo κ μ' θ) +
        (Jo κ μ 0)⁻¹ * (Jo κ μ' 0)⁻¹ * (Jo κ μ' 0 - Jo κ μ 0) * Jo κ μ' θ := by
      rw [yn_apply, yn_apply]; field_simp; ring
    rw [e]
    have i1 := hinv κ μ h1 h2 h3
    have i2 := hinv κ μ' h1 h2 h4
    calc _ ≤ ‖(Jo κ μ 0)⁻¹‖ * ‖Jo κ μ θ - Jo κ μ' θ‖ +
          ‖(Jo κ μ 0)⁻¹‖ * ‖(Jo κ μ' 0)⁻¹‖ * ‖Jo κ μ' 0 - Jo κ μ 0‖ * ‖Jo κ μ' θ‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, norm_mul]
      _ ≤ kmin⁻¹ * (A₀ * |μ - μ'|) + kmin⁻¹ * kmin⁻¹ * (A₀ * |μ - μ'|) * A₀ := by gcongr
      _ = (kmin⁻¹ * A₀ + kmin⁻¹ * kmin⁻¹ * A₀ * A₀) * |μ - μ'| := by ring
      _ ≤ A * |μ - μ'| := by
          gcongr
          have : 0 ≤ kmin⁻¹ * A₀ := by positivity
          linarith
  -- real values for `μ = 0`
  have hreal : ∀ κ θ, yn κ 0 θ = (((Jr κ 0)⁻¹ * Jr κ θ : ℝ) : ℂ) := fun κ θ => by
    rw [yn_apply, ← Jr_eq, ← Jr_eq]; push_cast; ring
  set c₁ := A₀⁻¹ * (2 / 3) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set μ₂ := min m₁ (c₁ / (2 * A)) with hμ₂
  have hμm : ∀ {μ : ℝ}, |μ| ≤ μ₂ → |μ| ≤ m₁ := fun h => h.trans (min_le_left _ _)
  have h0m : |(0 : ℝ)| ≤ m₁ := by rw [abs_zero]; exact hm₁0.le
  refine ⟨A, min kmin (c₁ / 2), μ₂, hAge, lt_min hk (by positivity), lt_min hm₁0 (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), fun κ μ h1 h2 h3 => ?_, fun κ μ θ h1 h2 h3 hθ => ?_,
    fun κ μ μ' θ h1 h2 h3 h4 hθ => hlip κ μ μ' θ h1 h2 (hμm h3) (hμm h4) hθ,
    fun κ μ θ h1 h2 h3 hθ => ?_, fun κ μ θ h1 h2 h3 hθ2 hθ3 => ?_⟩
  · exact (min_le_left _ _).trans (hJ0 κ μ h1 h2 (hμm h3))
  · have l1 : |μ| ≤ 1 := (hμm h3).trans (min_le_left _ _)
    obtain ⟨a1, a2⟩ := hA κ μ θ (hab κ h1 h2) l1 hθ
    have i1 := hinv κ μ h1 h2 (hμm h3)
    have hle : kmin⁻¹ * A₀ ≤ A := by
      have : 0 ≤ kmin⁻¹ * A₀ + kmin⁻¹ * kmin⁻¹ * A₀ * A₀ := by positivity
      linarith
    constructor
    · rw [yn_apply, norm_mul]
      exact (mul_le_mul i1 a1 (norm_nonneg _) hki.le).trans hle
    · rw [d1_yn, norm_mul]
      exact (mul_le_mul i1 a2 (norm_nonneg _) hki.le).trans hle
  · have a1 := hlip κ μ 0 θ h1 h2 (hμm h3) h0m hθ
    rw [sub_zero] at a1
    have a2 : (yn κ μ θ).im = (yn κ μ θ - yn κ 0 θ).im := by
      rw [Complex.sub_im, hreal, Complex.ofReal_im, sub_zero]
    rw [a2]
    exact (Complex.abs_im_le_norm _).trans a1
  · have hθ : |θ| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have a1 := hlip κ μ 0 θ h1 h2 (hμm h3) h0m hθ
    rw [sub_zero] at a1
    have a3 : A * |μ| ≤ c₁ / 2 := by
      calc A * |μ| ≤ A * (c₁ / (2 * A)) := by gcongr; exact h3.trans (min_le_right _ _)
        _ = c₁ / 2 := by field_simp
    have hκ0 : 0 < κ := hk.trans_le h1
    have a4 : c₁ ≤ (Jr κ 0)⁻¹ * Jr κ θ := by
      have p0 := Jr_pos hκ0 le_rfl (by norm_num : (0 : ℝ) ≤ 3)
      have b1 : Jr κ 0 ≤ A₀ := by
        have := (hA κ 0 0 (hab κ h1 h2) (by norm_num) h0).1
        rw [← Jr_eq, Complex.norm_real, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this
      have b2 := Jr_ge hκ0 hθ2 hθ3
      have b3 : A₀⁻¹ ≤ (Jr κ 0)⁻¹ := inv_anti₀ p0 b1
      have : 0 ≤ (Jr κ 0)⁻¹ := (inv_pos.2 p0).le
      rw [hc₁]; gcongr
    have a5 : (yn κ 0 θ).re = (Jr κ 0)⁻¹ * Jr κ θ := by rw [hreal, Complex.ofReal_re]
    have a6 := (Complex.abs_re_le_norm (yn κ μ θ - yn κ 0 θ)).trans a1
    rw [Complex.sub_re, a5, abs_le] at a6
    refine (min_le_right _ _).trans ?_
    linarith [a6.1]

/-- The Jost solutions do not vanish at the origin. -/
theorem YnBounds.Jo_ne {K A c μ₂ : ℝ} (h : YnBounds K A c μ₂) {κ μ : ℝ} (h1 : kmin ≤ κ) (h2 : κ ≤ K)
    (h3 : |μ| ≤ μ₂) : Jo κ μ 0 ≠ 0 := fun h0 => by
  have := h.ne κ μ h1 h2 h3
  rw [h0, norm_zero] at this
  linarith [h.c_pos]

/-- The integral `∫₀³ Im V Re y Im y` is not negative. -/
theorem YnBounds.im_int {K A c μ₂ : ℝ} (h : YnBounds K A c μ₂) {κ ν : ℝ} (h1 : kmin ≤ κ) (h2 : κ ≤ K)
    (h3 : |ν| ≤ μ₂) :
    0 ≤ ∫ θ in (0 : ℝ)..3, (Vp ν θ).im * ((yn κ ν θ).re * (yn κ ν θ).im) :=
  im_nonneg (kmin_pos.trans_le h1) (yn_ode κ ν) (by rw [yn_zero (h.Jo_ne h1 h2 h3)]; simp) (d1_yn_three κ ν)

end MHD
