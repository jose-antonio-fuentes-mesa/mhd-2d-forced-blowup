/-
Section 4.2 of the paper: the moving coordinates `z = Λ Ψ(t)⁻¹ x`, the size of the coefficients (4.4),
and Lemma 4.2, the nonlinear part `v̂` of the transport by the pump.
-/
import Mhd.Param.Weights

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

@[simp] theorem SF.ofReal_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SF E ℝ) :
    (ofReal f : SF E ℝ) = f := by ext x; rfl

/-- The variables `z₁, z₂` have the numbers `1, 2`. -/
def zi : Fin 2 → Fin 4 := ![1, 2]
/-- The variables `x₁, x₂` have the numbers `1, 2`. -/
def xi : Fin 2 → Fin 3 := ![1, 2]

theorem zi_ne_zero (b : Fin 2) : zi b ≠ 0 := by fin_cases b <;> decide
theorem zi_ne_three (b : Fin 2) : zi b ≠ 3 := by fin_cases b <;> decide
theorem xi_ne_zero (b : Fin 2) : xi b ≠ 0 := by fin_cases b <;> decide
theorem zi_cases (b : Fin 2) : zi b = 1 ∨ zi b = 2 := by fin_cases b <;> simp [zi]

namespace Config

variable {k : ℕ} (C : Config k)

/-- The interval of times `(t_a, t_b)`. -/
def Ia : Set ℝ := Ioo C.ta C.tb

/-- The entries of `Ψ(t)`. -/
def psi (i j : Fin 2) : SF (Pt 4) ℝ := lift 0 (C.Ψ i j)

/-- The entries of `Ψ(t)⁻¹`. -/
def psii (i j : Fin 2) : SF (Pt 4) ℝ :=
  !![C.psi 1 1, -C.psi 0 1; -C.psi 1 0, C.psi 0 0] i j

/-- The entries of `D(t)`. -/
def DD (i j : Fin 2) : SF (Pt 4) ℝ := lift 0 (Dmat C.φ i j)

/-- `κ(t)`, the square of the length of the first row of `Ψ⁻¹`, as a function of time. -/
def kapT : SF ℝ ℝ := C.Ψ 1 1 * C.Ψ 1 1 + C.Ψ 0 1 * C.Ψ 0 1

/-- The square of the length of the second row of `Ψ⁻¹`. -/
def kapT' : SF ℝ ℝ := C.Ψ 0 0 * C.Ψ 0 0 + C.Ψ 1 0 * C.Ψ 1 0

theorem kapT_apply (t : ℝ) : C.kapT t = C.Ψ 1 1 t * C.Ψ 1 1 t + C.Ψ 0 1 t * C.Ψ 0 1 t := rfl
theorem kapT'_apply (t : ℝ) : C.kapT' t = C.Ψ 0 0 t * C.Ψ 0 0 t + C.Ψ 1 0 t * C.Ψ 1 0 t := rfl

theorem one_le_kapT_mul (t : ℝ) : 1 ≤ C.kapT t * C.kapT' t := by
  have h := C.lin.det t
  rw [kapT_apply, kapT'_apply]
  nlinarith [sq_nonneg (C.Ψ 1 1 t * C.Ψ 1 0 t - C.Ψ 0 1 t * C.Ψ 0 0 t),
    sq_nonneg (C.Ψ 1 1 t * C.Ψ 1 0 t + C.Ψ 0 1 t * C.Ψ 0 0 t)]

theorem kapT_nonneg (t : ℝ) : 0 ≤ C.kapT t := by
  rw [kapT_apply]; nlinarith [mul_self_nonneg (C.Ψ 1 1 t), mul_self_nonneg (C.Ψ 0 1 t)]

theorem kapT'_nonneg (t : ℝ) : 0 ≤ C.kapT' t := by
  rw [kapT'_apply]; nlinarith [mul_self_nonneg (C.Ψ 0 0 t), mul_self_nonneg (C.Ψ 1 0 t)]

theorem kapT_pos (t : ℝ) : 0 < C.kapT t := by
  refine lt_of_le_of_ne (C.kapT_nonneg t) fun h => ?_
  have := C.one_le_kapT_mul t
  rw [← h, zero_mul] at this
  linarith

theorem mul_self_le (t : ℝ) (i j : Fin 2) : C.Ψ i j t * C.Ψ i j t ≤ C.L ^ 2 := by
  have h := C.lin.bound t i j
  have h2 := C.L_pos
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem kapT_le (t : ℝ) : C.kapT t ≤ 2 * C.L ^ 2 := by
  rw [kapT_apply]; linarith [C.mul_self_le t 1 1, C.mul_self_le t 0 1]

theorem kapT'_le (t : ℝ) : C.kapT' t ≤ 2 * C.L ^ 2 := by
  rw [kapT'_apply]; linarith [C.mul_self_le t 0 0, C.mul_self_le t 1 0]

/-- (4.2): `κ⁻¹ ≤ 2L²`. -/
theorem kapT_inv_le (t : ℝ) : (C.kapT t)⁻¹ ≤ 2 * C.L ^ 2 := by
  refine le_trans ?_ (C.kapT'_le t)
  rw [inv_le_iff_one_le_mul₀ (C.kapT_pos t), mul_comm]
  exact C.one_le_kapT_mul t

/-- `κ(t)⁻¹` as a function of time. -/
def kapiT : SF ℝ ℝ := ⟨fun t => (C.kapT t)⁻¹, C.kapT.contDiff.inv fun t => (C.kapT_pos t).ne'⟩

theorem kapiT_apply (t : ℝ) : C.kapiT t = (C.kapT t)⁻¹ := rfl

/-- `κ` and `κ⁻¹`, as functions of `(t, z, θ)`. -/
def kap : SF (Pt 4) ℝ := lift 0 C.kapT
def kapi : SF (Pt 4) ℝ := lift 0 C.kapiT

theorem kap_mul_kapi : C.kap * C.kapi = 1 := by
  ext p
  change C.kapT (p 0) * (C.kapT (p 0))⁻¹ = 1
  exact mul_inv_cancel₀ (C.kapT_pos _).ne'

theorem kap_eq : C.kap = C.psi 1 1 * C.psi 1 1 + C.psi 0 1 * C.psi 0 1 := rfl

/-- The point `x = Λ⁻¹ Ψ(t) z`. -/
def xx (i : Fin 2) : SF (Pt 4) ℝ := const C.Λ⁻¹ * (C.psi i 0 * X 1 + C.psi i 1 * X 2)

/-- The change of variables `(t, z, θ) ↦ (t, x)`. -/
def gx : Fin 3 → SF (Pt 4) ℝ := ![X 0, C.xx 0, C.xx 1]

/-- The derivative `∂^w φ` of the pump, at the point `x = Λ⁻¹ Ψ(t) z`. -/
def EE (w : List (Fin 3)) : SF (Pt 4) ℝ := subst C.gx (pdw w C.φ)

/-! ### Derivatives of these functions -/

@[simp] theorem pd_psi_ne {i : Fin 4} (hi : i ≠ 0) (a b : Fin 2) : pd i (C.psi a b) = 0 :=
  pd_lift_ne (Ne.symm hi) _

@[simp] theorem pd_psii_ne {i : Fin 4} (hi : i ≠ 0) (a b : Fin 2) : pd i (C.psii a b) = 0 := by
  fin_cases a <;> fin_cases b <;> simp [psii, hi]

@[simp] theorem pd_DD_ne {i : Fin 4} (hi : i ≠ 0) (a b : Fin 2) : pd i (C.DD a b) = 0 :=
  pd_lift_ne (Ne.symm hi) _

@[simp] theorem pd_kap_ne {i : Fin 4} (hi : i ≠ 0) : pd i C.kap = 0 := pd_lift_ne (Ne.symm hi) _
@[simp] theorem pd_kapi_ne {i : Fin 4} (hi : i ≠ 0) : pd i C.kapi = 0 := pd_lift_ne (Ne.symm hi) _

theorem pd_xx (b i : Fin 2) : pd (zi b) (C.xx i) = const C.Λ⁻¹ * C.psi i b := by
  have h := zi_ne_zero b
  rw [xx, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_psi_ne C h, pd_psi_ne C h]
  fin_cases b <;> simp [zi, pd_X]

theorem pd3_xx (i : Fin 2) : pd 3 (C.xx i) = 0 := by
  rw [xx, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_psi_ne C (by decide), pd_psi_ne C (by decide)]
  simp [pd_X]

theorem pd_EE (j : Fin 4) (w : List (Fin 3)) : pd j (C.EE w) =
    C.EE (0 :: w) * pd j (X 0) + C.EE (1 :: w) * pd j (C.xx 0) + C.EE (2 :: w) * pd j (C.xx 1) := by
  rw [EE, pd_subst, Fin.sum_univ_three]
  simp only [ofReal_real]
  rfl

theorem pdz_EE (b : Fin 2) (w : List (Fin 3)) : pd (zi b) (C.EE w) =
    const C.Λ⁻¹ * (C.EE (1 :: w) * C.psi 0 b + C.EE (2 :: w) * C.psi 1 b) := by
  rw [pd_EE, pd_xx, pd_xx, pd_X_ne (Ne.symm (zi_ne_zero b))]; ring

theorem pd3_EE (w : List (Fin 3)) : pd 3 (C.EE w) = 0 := by
  rw [pd_EE, pd3_xx, pd3_xx, pd_X_ne (by decide)]; ring

theorem t0_lt_ta : C.t₀ < C.ta := C.lin.t₀_lt
theorem tb_lt_t1 : C.tb < C.t₁ := C.lin.lt_t₁

theorem Ia_sub : C.Ia ⊆ Icc C.t₀ C.t₁ := fun _ ht =>
  ⟨(C.t0_lt_ta.trans ht.1).le, (ht.2.trans C.tb_lt_t1).le⟩

/-- `Ψ' = D Ψ` near the points with `t ∈ (t_a, t_b)`. -/
theorem pd0_psi {p : Pt 4} (hp : p 0 ∈ C.Ia) (i j : Fin 2) :
    ⇑(pd 0 (C.psi i j)) =ᶠ[𝓝 p] ⇑(∑ l, C.DD i l * C.psi l j) := by
  have ho : IsOpen {q : Pt 4 | q 0 ∈ C.Ia} := isOpen_Ioo.preimage (continuous_apply 0)
  filter_upwards [ho.mem_nhds hp] with q hq
  rw [psi, pd_lift_self, lift_apply, C.lin.ode _ (Ioo_subset_Icc_self hq), SF.sum_apply]
  rfl

end Config

/-! ### The classes of the coefficients, (4.4) -/

section Classes

variable {k : ℕ} {s : ℕ}

theorem d1_comp_org (F : SF3 ℝ) (h : ContDiff ℝ ∞ org) (t : ℝ) :
    d1 (comp org h F) t = pd 0 F (org t) := by
  rw [d1, D_comp_apply, pd_eq, D_apply]
  congr 1
  have h1 : HasDerivAt org (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [org] using hasDerivAt_id' t
    · simpa [org] using hasDerivAt_const t (0 : ℝ)
    · simpa [org] using hasDerivAt_const t (0 : ℝ)
  exact h1.deriv

theorem iterate_d1_comp_org (F : SF3 ℝ) (h : ContDiff ℝ ∞ org) (j : ℕ) :
    (fun f : SF ℝ ℝ => d1 f)^[j] (comp org h F) = comp org h (pdw (List.replicate j 0) F) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ, pdw_cons]
    ext t; exact d1_comp_org _ _ t

theorem inBall_org {ρ : ℝ} (t : ℝ) : InBall ρ (org t) := by
  change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ ρ ^ 2
  nlinarith [sq_nonneg ρ]

/-- Bounds for the derivatives of the pump at the origin. -/
theorem ev_bound_org (a b : Fin 3) (ha : a ≠ 0) (j : ℕ) : ∀ᶠ C in ev k, ∀ t ∈ C.Ia,
    |pdw (List.replicate j 0) (pd a (pd b C.φ)) (org t)| ≤ C.L ^ (2 * (j + 2)) := by
  filter_upwards [ev_m fun _ _ => j + 2] with C hC t ht
  have h1 := C.pump.bounds (List.replicate j 0 ++ [a, b]) (by simpa using hC) ⟨a, by simp, ha⟩ (org t)
    (C.Ia_sub ht) (inBall_org t)
  rw [pdw_append] at h1
  simpa using h1

theorem isO_DD (i j : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.DD i j)
    (Wt 0 one1) := by
  refine isO_time fun l => ⟨2 * (l + 2), ?_⟩
  have key : ∀ (F : Config k → SF3 ℝ), (∀ᶠ C in ev k, ∀ t ∈ C.Ia,
      |pdw (List.replicate l 0) (F C) (org t)| ≤ C.L ^ (2 * (l + 2))) →
      (∀ C, Dmat C.φ i j = comp org (contDiff_pi.2 fun i => by
        fin_cases i <;> [exact contDiff_id; exact contDiff_const; exact contDiff_const]) (F C)) →
      ∀ᶠ C in ev k, ∀ t ∈ C.Ia, ‖((fun h : SF ℝ ℝ => d1 h)^[l] (Dmat C.φ i j)) t‖ ≤
        C.L ^ (2 * (l + 2)) := by
    intro F hF he
    filter_upwards [hF] with C hC t ht
    rw [he, iterate_d1_comp_org]
    exact hC t ht
  have hn : ∀ a b : Fin 3, a ≠ 0 → ∀ᶠ C in ev k, ∀ t ∈ C.Ia,
      |pdw (List.replicate l 0) (-(pd a (pd b C.φ))) (org t)| ≤ C.L ^ (2 * (l + 2)) := by
    intro a b ha
    filter_upwards [ev_bound_org a b ha l] with C hC t ht
    rw [pdw_neg, coe_neg, Pi.neg_apply, abs_neg]; exact hC t ht
  fin_cases i <;> fin_cases j
  · exact key (fun C => -(pd 1 (pd 2 C.φ))) (hn 1 2 (by decide)) fun C => rfl
  · exact key (fun C => -(pd 2 (pd 2 C.φ))) (hn 2 2 (by decide)) fun C => rfl
  · exact key (fun C => pd 1 (pd 1 C.φ)) (ev_bound_org 1 1 (by decide) l) fun C => rfl
  · exact key (fun C => pd 1 (pd 2 C.φ)) (ev_bound_org 1 2 (by decide) l) fun C => rfl

theorem bd_psi (i j : Fin 2) :
    Bd (fr4 (fun C : Config k => C.Ia) s) [] (fun C => C.psi i j) (Wt 0 one1) :=
  bd_nil_iff.2 ⟨1, Eventually.of_forall fun C p _ => by
    rw [Wt_one, zpow_zero, mul_one, pow_one]; exact C.lin.bound _ i j⟩

theorem isO_psi (i j : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.psi i j)
    (Wt 0 one1) := by
  refine isO_iff_forall_isOn.2 fun m => ?_
  induction m generalizing i j with
  | zero => exact isOn_zero (bd_psi i j)
  | succ m ih =>
    refine IsOn.succ (bd_psi i j) fun l => ?_
    by_cases hl : l = 0
    · subst hl
      have h1 : IsOn (fr4 (fun C : Config k => C.Ia) s) m
          (fun C => C.DD i 0 * C.psi 0 j + C.DD i 1 * C.psi 1 j) (Wt 0 one1) :=
        ((((isO_DD i 0).isOn m).mul (ih 0 j)).mono (.of_le (Eventually.of_forall fun C p _ => by
          simp [Wt_one]))).add ((((isO_DD i 1).isOn m).mul (ih 1 j)).mono
            (.of_le (Eventually.of_forall fun C p _ => by simp [Wt_one])))
      refine (h1.mono (.of_le (Eventually.of_forall fun C p _ => ?_))).congr
        (Eventually.of_forall fun C p hp => ?_)
      · rw [Wt_one, zpow_zero, mul_one]; exact fr4_one_le_cost C 0
      · refine EventuallyEq.symm ((C.pd0_psi hp.1 i j).trans (Eventually.of_forall fun q => ?_))
        rw [Fin.sum_univ_two]
    · refine (((isO_zero_wt (𝕜 := ℝ) (a := 0) (ς := one1)
        (Eventually.of_forall fun _ _ _ => zero_le_one)).isOn m).mono
          (.of_le (Eventually.of_forall fun C p _ => ?_))).congr' fun C => (C.pd_psi_ne hl i j).symm
      rw [Wt_one, zpow_zero, mul_one]; exact fr4_one_le_cost C l

/-- A derivative in time of `Ψ` costs only powers of `L`. -/
theorem isO_pd0_psi (i j : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s)
    (fun C => pd 0 (C.psi i j)) (Wt 0 one1) := by
  have h1 := ((isO_DD (k := k) (s := s) i 0).coef_mul (isO_psi 0 j) le_rfl).add
    ((isO_DD i 1).coef_mul (isO_psi 1 j) le_rfl)
  refine (h1.up (b := 0) (by norm_num)).congr (Eventually.of_forall fun C p hp => ?_)
  refine EventuallyEq.symm ((C.pd0_psi hp.1 i j).trans (Eventually.of_forall fun q => ?_))
  rw [Fin.sum_univ_two]

theorem isO_psii (i j : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.psii i j)
    (Wt 0 one1) := by
  fin_cases i <;> fin_cases j
  · exact isO_psi 1 1
  · exact (isO_psi 0 1).neg
  · exact (isO_psi 1 0).neg
  · exact isO_psi 0 0

theorem isO_pd0_psii (i j : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s)
    (fun C => pd 0 (C.psii i j)) (Wt 0 one1) := by
  fin_cases i <;> fin_cases j
  · exact isO_pd0_psi 1 1
  · exact (isO_pd0_psi 0 1).neg.congr' fun C => (map_neg _ _).symm
  · exact (isO_pd0_psi 1 0).neg.congr' fun C => (map_neg _ _).symm
  · exact isO_pd0_psi 0 0

theorem isO_kap : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.kap) (Wt 0 one1) :=
  (((isO_psi 1 1).coef_mul (isO_psi 1 1) (d := 0) (by norm_num)).add
    ((isO_psi 0 1).coef_mul (isO_psi 0 1) (d := 0) (by norm_num))).congr' fun C => C.kap_eq.symm

theorem isO_pd0_kap : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => pd 0 C.kap) (Wt 0 one1) := by
  have h := fun i j : Fin 2 => (isO_psi (k := k) (s := s) i j).coef_mul (isO_pd0_psi i j)
    (d := 0) (by norm_num)
  refine (((h 1 1).add (h 1 1)).add ((h 0 1).add (h 0 1))).congr' fun C => ?_
  rw [Config.kap_eq, map_add, pd_mul, pd_mul]

theorem isO_kapi : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.kapi) (Wt 0 one1) := by
  have h1 : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.kap) (fun _ _ => 1) :=
    isO_kap.mono (.of_le (Eventually.of_forall fun C p _ => by simp [Wt_one]))
  refine (h1.inv (G := fun C => C.kapi) (fun C => C.kap_mul_kapi) (bd_nil_iff.2 ⟨3, ?_⟩)).mono
    (.of_le (Eventually.of_forall fun C p _ => by simp [Wt_one]))
  refine Eventually.of_forall fun C p _ => ?_
  have h2 := C.kapT_inv_le (p 0)
  have h3 : 0 ≤ (C.kapT (p 0))⁻¹ := (inv_pos.2 (C.kapT_pos _)).le
  change ‖(C.kapT (p 0))⁻¹‖ ≤ _
  rw [Real.norm_of_nonneg h3, mul_one]
  have := C.hL
  have : 0 ≤ C.L ^ 2 := by positivity
  calc _ ≤ 2 * C.L ^ 2 := h2
    _ ≤ C.L * C.L ^ 2 := by gcongr
    _ = C.L ^ 3 := by ring

theorem isO_Λinv : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => (const C.Λ⁻¹ : SF (Pt 4) ℝ))
    (Wt (-1) one1) :=
  isO_const_wt ⟨0, Eventually.of_forall fun C => by
    rw [pow_zero, one_mul, zpow_neg_one, Real.norm_of_nonneg (inv_pos.2 C.Λ_pos).le]⟩

theorem isO_Λ : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => (const C.Λ : SF (Pt 4) ℝ))
    (Wt 1 one1) :=
  isO_const_wt ⟨0, Eventually.of_forall fun C => by
    rw [pow_zero, one_mul, zpow_one, Real.norm_of_nonneg C.Λ_pos.le]⟩

theorem isO_xx (i : Fin 2) : IsO (fr4 (fun C : Config k => C.Ia) s) (fun C => C.xx i)
    (Wt (-1) one1) :=
  isO_Λinv.coef_mul (((isO_psi i 0).coef_mul (isO_z (Or.inl rfl)) le_rfl).add
    ((isO_psi i 1).coef_mul (isO_z (Or.inr rfl)) le_rfl)) (by norm_num)

/-- The points `x` are in the core of the pump, `|x| ≤ 1/(8L)`. -/
theorem Config.xx_small (C : Config k) {p : Pt 4} (h1 : |p 1| < 4) (h2 : |p 2| < 4) :
    C.xx 0 p ^ 2 + C.xx 1 p ^ 2 ≤ (1 / (8 * C.L)) ^ 2 := by
  have hL := C.hL
  have L0 := C.L_pos
  have hx : ∀ i, |C.xx i p| ≤ C.Λ⁻¹ * (8 * C.L) := by
    intro i
    have b1 := C.lin.bound (p 0) i 0
    have b2 := C.lin.bound (p 0) i 1
    change |C.Λ⁻¹ * (C.Ψ i 0 (p 0) * p 1 + C.Ψ i 1 (p 0) * p 2)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.2 C.Λ_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 C.Λ_pos).le
    calc _ ≤ |C.Ψ i 0 (p 0) * p 1| + |C.Ψ i 1 (p 0) * p 2| := abs_add_le _ _
      _ ≤ C.L * 4 + C.L * 4 := by
          rw [abs_mul, abs_mul]; gcongr
      _ = 8 * C.L := by ring
  have hΛ : C.Λ⁻¹ * (8 * C.L) ≤ 1 / (16 * C.L) := by
    have h3 := C.L20_le_Λ
    have h4 : 128 * C.L ^ 2 ≤ C.L ^ 20 := by
      have h5 : (2 : ℝ) ^ 18 ≤ C.L ^ 18 := by gcongr
      have h6 : 0 ≤ C.L ^ 2 := by positivity
      calc 128 * C.L ^ 2 ≤ 2 ^ 18 * C.L ^ 2 := by gcongr; norm_num
        _ ≤ C.L ^ 18 * C.L ^ 2 := by gcongr
        _ = C.L ^ 20 := by ring
    rw [inv_mul_le_iff₀ C.Λ_pos, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have e : ∀ i, C.xx i p ^ 2 ≤ (1 / (16 * C.L)) ^ 2 := by
    intro i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hx i).trans hΛ) 2
  have e2 : (1 / (8 * C.L)) ^ 2 = 4 * (1 / (16 * C.L)) ^ 2 := by field_simp; norm_num
  rw [e2]
  nlinarith [e 0, e 1, sq_nonneg (1 / (16 * C.L))]

theorem Config.inBall_gx (C : Config k) {p : Pt 4} (h1 : |p 1| < 4) (h2 : |p 2| < 4) :
    InBall (1 / (8 * C.L)) (fun i => C.gx i p) := C.xx_small h1 h2

/-- (4.4): the derivatives of `φ` that contain a derivative in `x` are `O(1)`. -/
theorem isO_EE (w : List (Fin 3)) (hw : ∃ i ∈ w, i ≠ 0) :
    IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => C.EE w) (Wt 0 one1) := by
  have h0 : ∀ w : List (Fin 3), (∃ i ∈ w, i ≠ 0) →
      Bd (fr4 (fun C : Config k => C.Ia) (s + 1)) [] (fun C => C.EE w) (Wt 0 one1) := by
    intro w hw
    refine bd_nil_iff.2 ⟨2 * w.length, ?_⟩
    filter_upwards [ev_m fun _ _ => w.length] with C hC p hp
    rw [Wt_one, zpow_zero, mul_one, Real.norm_eq_abs]
    refine C.pump.bounds w hC hw _ (C.Ia_sub hp.1) ((C.inBall_gx hp.2.1 hp.2.2).mono ?_ ?_)
    · have := C.L_pos; positivity
    · exact one_div_le_one_div_of_le C.L_pos (by linarith [C.L_pos])
  refine isO_iff_forall_isOn.2 fun m => ?_
  induction m generalizing w with
  | zero => exact isOn_zero (h0 w hw)
  | succ m ih =>
    refine IsOn.succ (h0 w hw) fun j => ?_
    have hw' : ∀ i : Fin 3, ∃ l ∈ i :: w, l ≠ 0 := fun i => by
      obtain ⟨l, h1, h2⟩ := hw; exact ⟨l, List.mem_cons_of_mem _ h1, h2⟩
    -- the derivatives of the change of variables
    have hx0 : IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
        (fun _ => (pd j (X 0) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
      by_cases hj : (0 : Fin 4) = j
      · subst hj; exact isO_one.congr' fun C => (pd_X_self 0).symm
      · exact (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)).congr'
          fun C => (pd_X_ne hj).symm
    have hxi : ∀ i : Fin 2, IsO (fr4 (fun C : Config k => C.Ia) (s + 1))
        (fun C => pd j (C.xx i)) (Wt 0 one1) := by
      intro i
      by_cases hj : j = 0
      · subst hj
        have h1 : IsO (fr4 (fun C : Config k => C.Ia) (s + 1)) (fun C => const C.Λ⁻¹ *
            (pd 0 (C.psi i 0) * X 1 + pd 0 (C.psi i 1) * X 2)) (Wt 0 one1) :=
          isO_Λinv.coef_mul (((isO_pd0_psi i 0).coef_mul (isO_z (Or.inl rfl)) le_rfl).add
            ((isO_pd0_psi i 1).coef_mul (isO_z (Or.inr rfl)) le_rfl)) (by norm_num)
        refine h1.congr' fun C => ?_
        rw [Config.xx, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_X_ne (by decide),
          pd_X_ne (by decide)]
        ring
      · exact ((isO_xx i).pdz hj).up (by norm_num)
    have h1 := (((ih (0 :: w) (hw' 0)).mul (hx0.isOn m)).add
      ((ih (1 :: w) (hw' 1)).mul ((hxi 0).isOn m))).add ((ih (2 :: w) (hw' 2)).mul ((hxi 1).isOn m))
    refine (h1.mono (.of_le (Eventually.of_forall fun C p _ => ?_))).congr' fun C => (C.pd_EE j w).symm
    rw [Wt_one, zpow_zero, mul_one, mul_one]; exact fr4_one_le_cost C j

end Classes

end MHD
