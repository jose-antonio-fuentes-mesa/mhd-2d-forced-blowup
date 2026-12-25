/-
Section 6.1 of the paper, continued: the values of the weight `𝗐`, the field `σ`, the weight `𝗉`.
-/
import Mhd.Stage1.Pulses

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

namespace Config

variable {k : ℕ} (C : Config k)

/-! ### The weight `𝗐` on the intervals `I_j` -/

theorem gap_τ {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * C.N) : C.τ i + 1 / C.L ≤ C.τ j := by
  have h1 := C.lin.gap i (by have : C.N = NN k C.Q₁ C.c := rfl; omega)
  exact h1.trans (C.τ_mono (Nat.succ_le_of_lt hij) hj)

theorem Λinv_le : C.Λ⁻¹ ≤ 1 / C.L := by
  rw [one_div]
  refine inv_anti₀ C.L_pos ?_
  have := C.L_pow_le_Λ (n := 1) (by have := C.hQ₁; omega)
  rwa [pow_one] at this

theorem Λinv_pos : 0 < C.Λ⁻¹ := inv_pos.2 C.Λ_pos

/-- The pulses are disjoint. -/
theorem sep_τ {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * C.N) : C.τ i ≤ C.τ j - C.Λ⁻¹ := by
  linarith [C.gap_τ hij hj, C.Λinv_le]

theorem wf_eq {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2 * C.N) (h1 : j = 1 ∨ C.τ (j - 1) < t)
    (h2 : t ≤ C.τ j) : C.wf t = C.wj j := by
  rw [wf, wj, ← Finset.prod_Ico_consecutive _ hj hj']
  have e1 : ∏ i ∈ Finset.Ico 1 j, (if t ≤ C.τ i then (C.rho i)⁻¹ else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ite_eq_right ?_
    rw [Finset.mem_Ico] at hi
    rcases h1 with rfl | h1
    · omega
    · exact not_le.2 ((C.τ_mono (by omega) (by omega)).trans_lt h1)
  rw [e1, one_mul]
  refine Finset.prod_congr rfl fun i hi => ite_eq_left ?_
  rw [Finset.mem_Ico] at hi
  exact h2.trans (C.τ_mono hi.1 (by omega))

theorem wf_last {t : ℝ} (h : C.tB < t) : C.wf t = 1 := by
  refine Finset.prod_eq_one fun i hi => ite_eq_right ?_
  rw [Finset.mem_Ico] at hi
  exact not_le.2 ((C.τ_mono (by omega) le_rfl).trans_lt h)

theorem wf_tB : C.wf C.tB = 1 := by
  refine Finset.prod_eq_one fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  refine ite_eq_right (not_le.2 ?_)
  have := C.gap_τ hi.2 le_rfl
  have h2 := C.invL_pos
  change C.τ i < C.τ (2 * C.N)
  linarith

theorem wf_τ0 {t : ℝ} (h : t ≤ C.τ 0) (hN : 1 ≤ C.N) : C.wf t = C.wj 1 :=
  C.wf_eq le_rfl (by omega) (Or.inl rfl) (h.trans (C.τ_mono zero_le_one (by omega)))

/-! ### The pulses -/

/-- The area of the pulse number `j`. -/
def ar (j : ℕ) : ℝ := if j < 2 * C.N then 2 * C.L else C.L

theorem ar_pos (j : ℕ) : 0 < C.ar j := by
  have := C.L_pos
  rw [ar]; split_ifs <;> linarith

theorem ar_le (j : ℕ) : C.ar j ≤ 2 * C.L := by
  have := C.L_pos
  rw [ar]; split_ifs <;> linarith

/-- The functions `s_j` of (6.2). -/
def sj (j : ℕ) : SF ℝ ℝ := const (C.ar j) * stA C.Λ (C.τ j) 1

theorem sj_apply (j : ℕ) (t : ℝ) : C.sj j t = C.ar j * stF (C.Λ * (t - C.τ j) + 1) := rfl

/-- The time interval of the pulse number `j`. -/
def pulse (j : ℕ) : Set ℝ := Icc (C.τ j - C.Λ⁻¹) (C.τ j)

theorem sj_before {j : ℕ} {t : ℝ} (h : t ≤ C.τ j - C.Λ⁻¹) : C.sj j t = 0 := by
  have h1 := C.Λ_pos
  rw [sj_apply, stF_zero, mul_zero]
  have : C.Λ * (t - C.τ j) ≤ C.Λ * (-C.Λ⁻¹) := by gcongr; linarith
  rw [mul_neg, mul_inv_cancel₀ h1.ne'] at this
  linarith

theorem sj_after {j : ℕ} {t : ℝ} (h : C.τ j ≤ t) : C.sj j t = C.ar j := by
  have h1 := C.Λ_pos
  rw [sj_apply, stF_one, mul_one]
  have : 0 ≤ C.Λ * (t - C.τ j) := mul_nonneg h1.le (by linarith)
  linarith

theorem abs_sj_le (j : ℕ) (t : ℝ) : |C.sj j t| ≤ 2 * C.L := by
  have h := C.ar_pos j
  rw [sj_apply, abs_of_nonneg (mul_nonneg h.le (stF_nonneg _))]
  exact (mul_le_of_le_one_right h.le (stF_le_one _)).trans (C.ar_le j)

theorem itd_sj (j n : ℕ) (t : ℝ) :
    itd n (C.sj j) t = C.ar j * (C.Λ ^ n * itd n stF (C.Λ * (t - C.τ j) + 1)) := by
  rw [sj, itd_const_mul, itd_stA]; rfl

theorem itd_sj_zero {j n : ℕ} {t : ℝ} (h : t ∉ C.pulse j) : itd (n + 1) (C.sj j) t = 0 := by
  have h1 := C.Λ_pos
  rw [itd_sj, itd_stF_zero, mul_zero, mul_zero]
  rw [pulse, mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · left
    have : C.Λ * (t - C.τ j) < C.Λ * (-C.Λ⁻¹) := mul_lt_mul_of_pos_left (by linarith) h1
    rw [mul_neg, mul_inv_cancel₀ h1.ne'] at this
    linarith
  · right
    have : 0 < C.Λ * (t - C.τ j) := mul_pos h1 (by linarith)
    linarith

/-- The set of the indices of the pulses. -/
def ixs : Finset ℕ := Finset.Icc 1 (2 * C.N)

theorem mem_ixs {j : ℕ} : j ∈ C.ixs ↔ 1 ≤ j ∧ j ≤ 2 * C.N := Finset.mem_Icc
theorem card_ixs : C.ixs.card = 2 * C.N := by rw [ixs, Nat.card_Icc]; omega

/-- The external field `σ(t)`. -/
def sigma : SF ℝ ℝ := ∑ j ∈ C.ixs, d1 (C.sj j)
/-- The coefficient `σ⁺` of (6.5). -/
def sigP : SF ℝ ℝ := ∑ j ∈ C.ixs, const (C.kj j) * d1 (C.sj j)
/-- The coefficient `σ⁻` of (6.5). -/
def sigM : SF ℝ ℝ := ∑ j ∈ C.ixs, const (C.kj j)⁻¹ * d1 (C.sj j)

/-- The number of pulses that act at the time `t`. -/
def np (t : ℝ) : ℝ := ∑ j ∈ C.ixs, (C.pulse j).indicator (fun _ => (1 : ℝ)) t

theorem np_nonneg (t : ℝ) : 0 ≤ C.np t :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem np_le (t : ℝ) : C.np t ≤ 2 * C.N := by
  calc C.np t ≤ ∑ _j ∈ C.ixs, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
        indicator_le_self' (fun _ _ => zero_le_one) _
    _ = 2 * C.N := by rw [Finset.sum_const, card_ixs]; simp

/-- The weight `𝗉(t)`: of size `Λ` during the pulses and `1` otherwise. -/
def pf (t : ℝ) : ℝ := 1 + C.Λ * C.np t

theorem one_le_pf (t : ℝ) : 1 ≤ C.pf t := by
  have := mul_nonneg C.Λ_pos.le (C.np_nonneg t)
  rw [pf]; linarith
theorem pf_pos (t : ℝ) : 0 < C.pf t := zero_lt_one.trans_le (C.one_le_pf t)

/-- There are no pulses after `t_B`. -/
theorem np_zero {t : ℝ} (h : C.tB < t) : C.np t = 0 := by
  refine Finset.sum_eq_zero fun j hj => indicator_of_notMem ?_ _
  intro h1
  have h2 := C.τ_mono (C.mem_ixs.1 hj).2 le_rfl
  have : C.tB = C.τ (2 * C.N) := rfl
  linarith [h1.2]

theorem pf_last {t : ℝ} (h : C.tB < t) : C.pf t = 1 := by rw [pf, C.np_zero h, mul_zero, add_zero]

theorem sum_pulse_le {f : ℕ → SF ℝ ℝ} {n : ℕ} {B t : ℝ}
    (h : ∀ j ∈ C.ixs, t ∈ C.pulse j → |itd n (f j) t| ≤ B)
    (h0 : ∀ j ∈ C.ixs, t ∉ C.pulse j → itd n (f j) t = 0) :
    |itd n (∑ j ∈ C.ixs, f j) t| ≤ B * C.np t := by
  rw [itd_sum, SF.sum_apply, np, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  by_cases ht : t ∈ C.pulse j
  · rw [indicator_of_mem ht, mul_one]; exact h j hj ht
  · rw [indicator_of_notMem ht, mul_zero, h0 j hj ht, abs_zero]

/-! ### The integral of `𝗉` -/

theorem intervalIntegrable_ind (j : ℕ) (a b : ℝ) :
    IntervalIntegrable ((C.pulse j).indicator fun _ => (1 : ℝ)) volume a b := by
  rw [intervalIntegrable_iff]
  exact ((integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).integrableOn

theorem integral_ind_le (j : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, (C.pulse j).indicator (fun _ => (1 : ℝ)) t ≤ C.Λ⁻¹ := by
  rw [intervalIntegral.integral_of_le hab]
  refine (setIntegral_le_integral ((integrableOn_const
    (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun t => indicator_nonneg (fun _ _ => zero_le_one) t)).trans ?_
  have e : (volume : Measure ℝ).real (Icc (C.τ j - C.Λ⁻¹) (C.τ j)) = C.Λ⁻¹ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by have := C.Λinv_pos; linarith)]
    ring
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, e]

theorem intervalIntegrable_np (a b : ℝ) : IntervalIntegrable C.np volume a b := by
  have := IntervalIntegrable.sum C.ixs (f := fun j => (C.pulse j).indicator fun _ => (1 : ℝ))
    (μ := volume) (a := a) (b := b) fun j _ => C.intervalIntegrable_ind j a b
  refine this.congr fun t _ => ?_
  rw [Finset.sum_apply]; rfl

theorem intervalIntegrable_pf (a b : ℝ) : IntervalIntegrable C.pf volume a b :=
  (intervalIntegrable_const).add ((C.intervalIntegrable_np a b).const_mul _)

theorem integral_pf_le {a b : ℝ} (hab : a ≤ b) : ∫ t in a..b, C.pf t ≤ (b - a) + 2 * C.N := by
  have h1 : ∫ t in a..b, C.pf t = (b - a) + C.Λ * ∫ t in a..b, C.np t := by
    have := intervalIntegral.integral_add (μ := volume) (a := a) (b := b)
      (intervalIntegrable_const (c := (1 : ℝ))) ((C.intervalIntegrable_np a b).const_mul C.Λ)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one] at this
    exact this
  have h2 : ∫ t in a..b, C.np t ≤ 2 * C.N * C.Λ⁻¹ := by
    have e : ∫ t in a..b, C.np t = ∑ j ∈ C.ixs, ∫ t in a..b, (C.pulse j).indicator (fun _ => (1 : ℝ)) t :=
      intervalIntegral.integral_finsetSum fun j _ => C.intervalIntegrable_ind j a b
    rw [e]
    calc _ ≤ ∑ _j ∈ C.ixs, C.Λ⁻¹ := Finset.sum_le_sum fun j _ => C.integral_ind_le j hab
      _ = 2 * C.N * C.Λ⁻¹ := by rw [Finset.sum_const, card_ixs]; simp
  rw [h1]
  have h3 : C.Λ * ∫ t in a..b, C.np t ≤ C.Λ * (2 * C.N * C.Λ⁻¹) :=
    mul_le_mul_of_nonneg_left h2 C.Λ_pos.le
  have h4 : C.Λ * (2 * C.N * C.Λ⁻¹) = 2 * C.N := by
    have := C.Λ_pos.ne'
    field_simp
  linarith

end Config

/-! ### The classes -/

section Classes

variable {k : ℕ} {J : Config k → Set ℝ}

/-- The weights `𝗉`, `𝗐` and `𝗉𝗐`. -/
def wp : Weight k 4 := fun C p => C.pf (p 0)
def ww : Weight k 4 := fun C p => C.wf (p 0)
def wpw : Weight k 4 := fun C p => C.pf (p 0) * C.wf (p 0)

theorem timeW_wp : TimeW (wp : Weight k 4) := fun _ _ _ h => by simp only [wp, h]
theorem timeW_ww : TimeW (ww : Weight k 4) := fun _ _ _ h => by simp only [ww, h]
theorem timeW_wpw : TimeW (wpw : Weight k 4) := fun _ _ _ h => by simp only [wpw, h]

theorem ev_N_le (a b : ℝ) : ∀ᶠ C in ev k, a * C.N + b ≤ C.L :=
  ev_L fun Q₁ c => a * (NN k Q₁ c : ℝ) + b

theorem Config.N_pos (C : Config k) : 1 ≤ C.N := by
  have h1 := qq_ge k
  have h2 := C.hQ₁
  have h3 := C.c_pos
  have h4 : 0 < NN k C.Q₁ C.c := by
    unfold NN
    rw [Nat.ceil_pos]
    have : (0 : ℝ) < C.Q₁ := by exact_mod_cast (by omega : 0 < C.Q₁)
    have : (0 : ℝ) < qq k := by exact_mod_cast (by omega : 0 < qq k)
    positivity
  exact h4

theorem one_le_N : ∀ᶠ C in ev k, 1 ≤ C.N := Eventually.of_forall Config.N_pos

variable {𝓕 : Frame k 4}

theorem wle_ww_wpw : WLe 𝓕 ww wpw := .of_le (Eventually.of_forall fun C _ _ =>
  le_mul_of_one_le_left (C.wf_pos _).le (C.one_le_pf _))

theorem wle_ww_mul_ww : WLe 𝓕 (fun C p => ww C p * ww C p) wpw :=
  .of_le (Eventually.of_forall fun C _ _ =>
    mul_le_mul_of_nonneg_right ((C.wf_le_one _).trans (C.one_le_pf _)) (C.wf_pos _).le)

theorem wle_wp_mul_ww : WLe 𝓕 (fun C p => wp C p * ww C p) wpw := WLe.refl _

theorem pf_le : ∀ᶠ C in ev k, ∀ t, C.pf t ≤ C.L * C.Λ := by
  filter_upwards [ev_N_le (k := k) 2 1] with C hC t
  have h1 := C.np_le t
  have h2 := C.one_le_Λ
  have h3 := C.Λ_pos
  calc C.pf t ≤ C.Λ + C.Λ * (2 * C.N) := by rw [Config.pf]; gcongr
    _ = (2 * C.N + 1) * C.Λ := by ring
    _ ≤ C.L * C.Λ := by gcongr

/-- `𝗉𝗐 ≤ Λ𝗐` up to powers of `L`. -/
theorem wle_wpw_ww (a : ℤ) : WLe 𝓕 (Wt a wpw) (Wt (a + 1) ww) := by
  refine ⟨1, ?_⟩
  filter_upwards [pf_le (k := k)] with C hC p _
  have h1 := C.wf_pos (p 0)
  have h2 := Λz_pos C a
  rw [Wt, Wt, Λz_add, zpow_one, wpw, ww, pow_one]
  calc C.Λ ^ a * (C.pf (p 0) * C.wf (p 0)) ≤ C.Λ ^ a * (C.L * C.Λ * C.wf (p 0)) := by
        gcongr; exact hC _
    _ = _ := by ring

/-- Bounds for functions of time, with derivatives of size `L^N`. -/
def TB (h : Config k → SF ℝ ℝ) : Prop :=
  ∀ n, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ t ∈ C.Ia, |itd n (h C) t| ≤ C.L ^ N

theorem tb_of_isO {h : Config k → SF ℝ ℝ}
    (hh : IsO (fr4 (fun C : Config k => C.Ia) 0) (fun C => (lift 0 (h C) : SF (Pt 4) ℝ)) (Wt 0 one1)) :
    TB h := by
  intro n
  obtain ⟨N, hN⟩ := hh (List.replicate n 0)
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC t ht
  have h1 := hC ![t, 0, 0, 0] ⟨ht, by
    change |(0 : ℝ)| < 4 ∧ |(0 : ℝ)| < 4
    norm_num⟩
  rw [pdw_lift, ite_eq_left (fun j hj => List.eq_of_mem_replicate hj), List.length_replicate, Wt_one,
    zpow_zero, mul_one, wcost_replicate _ (fun j hj => List.eq_of_mem_replicate hj), fr4_cost_zero,
    pow_zero, one_pow, one_mul] at h1
  exact h1

theorem tb_kapT : TB (fun C : Config k => C.kapT) := tb_of_isO isO_kap
theorem tb_kapiT : TB (fun C : Config k => C.kapiT) := tb_of_isO isO_kapi

/-- Sums of functions supported in the pulses. -/
theorem isO_pulse_sum {f : Config k → ℕ → SF ℝ ℝ} {a : ℤ}
    (h : ∀ n, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ j ∈ C.ixs, ∀ t ∈ C.pulse j, t ∈ J C →
      |itd n (f C j) t| ≤ C.L ^ N * C.Λ ^ (a + 1 + n))
    (h0 : ∀ n C, ∀ j ∈ C.ixs, ∀ t ∉ C.pulse j, itd n (f C j) t = 0) :
    IsO (fr4 J 1) (fun C => (lift 0 (∑ j ∈ C.ixs, f C j) : SF (Pt 4) ℝ)) (Wt a wp) := by
  refine isO_lift (Eventually.of_forall fun C p _ => mul_nonneg (Λz_pos C a).le (C.pf_pos _).le)
    fun n => ?_
  obtain ⟨N, hN⟩ := h n
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  have h1 := C.sum_pulse_le (f := f C) (n := n) (t := p 0) (B := C.L ^ N * C.Λ ^ (a + 1 + n))
    (fun j hj ht => hC j hj _ ht hp.1) fun j hj ht => h0 n C j hj _ ht
  rw [Real.norm_eq_abs, fr4_cost_zero, pow_one]
  refine h1.trans ?_
  have e : C.Λ ^ (a + 1 + n) = C.Λ ^ a * C.Λ * C.Λ ^ n := by
    rw [Λz_add, Λz_add, zpow_one, zpow_natCast]
  have h2 : C.Λ * C.np (p 0) ≤ C.pf (p 0) := by rw [Config.pf]; linarith
  have h3 := Λz_pos C a
  have h4 := C.Λ_pos
  have h5 := C.L_pos
  rw [e, Wt, wp]
  calc C.L ^ N * (C.Λ ^ a * C.Λ * C.Λ ^ n) * C.np (p 0)
      = C.Λ ^ n * C.L ^ N * (C.Λ ^ a * (C.Λ * C.np (p 0))) := by ring
    _ ≤ _ := by gcongr

/-- Uniform bounds for the derivatives of the pulses. -/
theorem exists_bound_sj (n : ℕ) : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ a ≤ n, ∀ j t,
    |itd a (d1 (C.sj j)) t| ≤ C.L ^ N * C.Λ * C.Λ ^ a := by
  choose B hB0 hB using exists_bound_stF
  refine ⟨3, ?_⟩
  filter_upwards [ev_const_le_L (∑ a ∈ Finset.range (n + 1), B (a + 1))] with C hC a ha j t
  have h1 : B (a + 1) ≤ C.L := (Finset.single_le_sum (f := fun a => B (a + 1)) (fun i _ => hB0 _)
    (Finset.mem_range.2 (by omega))).trans hC
  have h4 := C.Λ_pos
  have h5 := C.L_pos
  have h2 := C.hL
  rw [← itd_succ', Config.itd_sj, abs_mul, abs_mul, abs_of_pos (C.ar_pos j), abs_of_pos (by positivity)]
  calc C.ar j * (C.Λ ^ (a + 1) * |itd (a + 1) stF (C.Λ * (t - C.τ j) + 1)|)
      ≤ (2 * C.L) * (C.Λ ^ (a + 1) * C.L) := by
        gcongr
        · exact C.ar_le j
        · exact (hB _ _).trans h1
    _ ≤ (C.L * C.L) * (C.Λ ^ (a + 1) * C.L) := by gcongr
    _ = _ := by ring

theorem itd_d1_sj_zero {C : Config k} {j n : ℕ} {t : ℝ} (h : t ∉ C.pulse j) :
    itd n (d1 (C.sj j)) t = 0 := by rw [← itd_succ']; exact C.itd_sj_zero h

/-- `σ = O(𝗉)`. -/
theorem isO_sigma : IsO (fr4 J 1) (fun C => (lift 0 C.sigma : SF (Pt 4) ℝ)) (Wt 0 wp) := by
  refine isO_pulse_sum (f := fun C j => d1 (C.sj j)) (fun n => ?_) fun n C j _ t ht => itd_d1_sj_zero ht
  obtain ⟨N, hN⟩ := exists_bound_sj (k := k) n
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC j _ t _ _
  refine (hC n le_rfl j t).trans (le_of_eq ?_)
  rw [Λz_add, zero_add, zpow_one, zpow_natCast]; ring

theorem isO_sig_aux {κ : Config k → ℕ → ℝ} (hκ : ∀ C j, |κ C j| ≤ 2 * C.L ^ 2) :
    IsO (fr4 J 1) (fun C => (lift 0 (∑ j ∈ C.ixs, const (κ C j) * d1 (C.sj j)) : SF (Pt 4) ℝ))
      (Wt 0 wp) := by
  refine isO_pulse_sum (f := fun C j => const (κ C j) * d1 (C.sj j)) (fun n => ?_)
    fun n C j _ t ht => ?_
  · obtain ⟨N, hN⟩ := exists_bound_sj (k := k) n
    refine ⟨N + 3, ?_⟩
    filter_upwards [hN] with C hC j _ t _ _
    have h1 := hC n le_rfl j t
    have h2 := C.hL
    have h3 := C.Λ_pos
    have h4 := C.L_pos
    rw [itd_const_mul]
    change |κ C j * itd n (d1 (C.sj j)) t| ≤ _
    rw [abs_mul, Λz_add, zero_add, zpow_one, zpow_natCast]
    calc _ ≤ (2 * C.L ^ 2) * (C.L ^ N * C.Λ * C.Λ ^ n) := by gcongr; exact hκ C j
      _ ≤ (C.L * C.L ^ 2) * (C.L ^ N * C.Λ * C.Λ ^ n) := by gcongr
      _ = _ := by ring
  · rw [itd_const_mul]
    change κ C j * itd n (d1 (C.sj j)) t = 0
    rw [itd_d1_sj_zero ht, mul_zero]

/-- `σ^± = O(𝗉)`. -/
theorem isO_sigP : IsO (fr4 J 1) (fun C => (lift 0 C.sigP : SF (Pt 4) ℝ)) (Wt 0 wp) :=
  isO_sig_aux (κ := fun C j => C.kj j) fun C j => by rw [abs_of_pos (C.kj_pos j)]; exact C.kj_le j
theorem isO_sigM : IsO (fr4 J 1) (fun C => (lift 0 C.sigM : SF (Pt 4) ℝ)) (Wt 0 wp) :=
  isO_sig_aux (κ := fun C j => (C.kj j)⁻¹) fun C j => by
    rw [abs_of_pos (inv_pos.2 (C.kj_pos j))]; exact C.kj_inv_le j

/-- `σκ - σ⁺ = O(Λ⁻¹𝗉)`, and the same for `κ⁻¹`. -/
theorem isO_sig_sub_aux {h : Config k → SF ℝ ℝ} (hh : TB h) (hJ : ∀ C, J C ⊆ Ici (C.τ 0)) :
    IsO (fr4 J 1) (fun C => (lift 0 (∑ j ∈ C.ixs, d1 (C.sj j) * (h C - const (h C (C.τ j)))) :
      SF (Pt 4) ℝ)) (Wt (-1) wp) := by
  refine isO_pulse_sum (f := fun C j => d1 (C.sj j) * (h C - const (h C (C.τ j)))) (fun n => ?_)
    fun n C j _ t ht => ?_
  · obtain ⟨N, hN⟩ := exists_bound_sj (k := k) n
    choose N' hN' using hh
    have hev : ∀ᶠ C in ev k, ∀ b ∈ Finset.range (n + 2), ∀ t ∈ C.Ia,
        |itd b (h C) t| ≤ C.L ^ (∑ b ∈ Finset.range (n + 2), N' b) := by
      rw [Finset.eventually_all]
      intro b hb
      filter_upwards [hN' b] with C hC t ht
      exact (hC t ht).trans (pow_le_pow_right₀ C.one_le_L
        (Finset.single_le_sum (f := N') (fun _ _ => Nat.zero_le _) hb))
    set M := ∑ b ∈ Finset.range (n + 2), N' b with hM
    refine ⟨n + N + M, ?_⟩
    filter_upwards [hN, hev] with C h1 h2 j hj t ht htJ
    have h3 := C.Λ_pos
    have h4 := C.L_pos
    have h5 := C.hL
    have hjN := (C.mem_ixs.1 hj).2
    -- the times are in the interval `(t_a, t_b)`
    have hτ : C.τ j ∈ C.Ia := C.τ_mem_Ia hjN
    have htI : t ∈ C.Ia := by
      refine ⟨?_, ht.2.trans_lt hτ.2⟩
      have := hJ C htJ
      have e1 := C.ta_lt_τ0
      have e2 := C.invL_pos
      rw [mem_Ici] at this
      linarith
    have hg : ∀ b ≤ n, ‖itd b (h C - const (h C (C.τ j))) t‖ ≤ (C.L ^ M * C.Λ⁻¹) * C.Λ ^ b := by
      intro b hb
      cases b with
      | zero =>
        rw [pow_zero, mul_one]
        change ‖h C t - h C (C.τ j)‖ ≤ _
        have hc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := ⇑(h C))
          (f' := fun t => d1 (h C) t) (s := Icc t (C.τ j)) (C := C.L ^ M) (x := C.τ j) (y := t)
          (fun x _ => ((h C).hasDerivAt x).hasDerivWithinAt) (fun x hx => ?_) (convex_Icc _ _)
          ⟨ht.2, le_rfl⟩ ⟨le_rfl, ht.2⟩
        · refine hc.trans ?_
          gcongr
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1]
        · exact h2 1 (Finset.mem_range.2 (by omega)) x ⟨htI.1.trans_le hx.1, hx.2.trans_lt hτ.2⟩
      | succ b =>
        have e : itd (b + 1) (h C - const (h C (C.τ j))) = itd (b + 1) (h C) := by
          have := itd_add (b + 1) (h C) (const (-(h C (C.τ j))))
          rw [itd_const_succ, add_zero, map_neg, ← sub_eq_add_neg] at this
          exact this
        rw [e]
        refine (h2 (b + 1) (Finset.mem_range.2 (by omega)) t htI).trans ?_
        have : C.L ^ M * C.Λ⁻¹ * C.Λ ^ (b + 1) = C.L ^ M * C.Λ ^ b := by
          rw [pow_succ]; field_simp
        rw [this]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ C.one_le_Λ)
    have h6 := norm_itd_mul_le (f := d1 (C.sj j)) (g := h C - const (h C (C.τ j))) (t := t) (n := n)
      (A := C.L ^ N * C.Λ) (B := C.L ^ M * C.Λ⁻¹) (c := C.Λ) (by positivity) h3.le
      (fun a ha => h1 a ha j t) hg
    rw [Real.norm_eq_abs] at h6
    refine h6.trans ?_
    have e2 : C.Λ ^ ((-1 : ℤ) + 1 + n) = C.Λ ^ n := by rw [neg_add_cancel, zero_add, zpow_natCast]
    rw [e2]
    calc 2 ^ n * (C.L ^ N * C.Λ) * (C.L ^ M * C.Λ⁻¹) * C.Λ ^ n
        = 2 ^ n * C.L ^ N * C.L ^ M * C.Λ ^ n * (C.Λ * C.Λ⁻¹) := by ring
      _ = 2 ^ n * C.L ^ N * C.L ^ M * C.Λ ^ n := by rw [mul_inv_cancel₀ h3.ne', mul_one]
      _ ≤ C.L ^ n * C.L ^ N * C.L ^ M * C.Λ ^ n := by gcongr
      _ = _ := by rw [pow_add, pow_add]
  · have : ⇑(d1 (C.sj j)) =ᶠ[𝓝 t] ⇑(0 : SF ℝ ℝ) := by
      filter_upwards [(isClosed_Icc (a := C.τ j - C.Λ⁻¹) (b := C.τ j)).isOpen_compl.mem_nhds ht] with u hu
      exact itd_d1_sj_zero (n := 0) hu
    have h2 : ⇑(d1 (C.sj j) * (h C - const (h C (C.τ j))) : SF ℝ ℝ) =ᶠ[𝓝 t] ⇑(const 0 : SF ℝ ℝ) := by
      filter_upwards [this] with u hu
      rw [coe_mul, Pi.mul_apply, hu]; exact zero_mul _
    rw [(itd_congr h2 n).eq_of_nhds]
    cases n with
    | zero => rfl
    | succ n => rw [itd_const_succ]; rfl

theorem isO_sigP_sub (hJ : ∀ C, J C ⊆ Ici (C.τ 0)) :
    IsO (fr4 J 1) (fun C => (lift 0 (C.sigma * C.kapT - C.sigP) : SF (Pt 4) ℝ)) (Wt (-1) wp) := by
  refine (isO_sig_sub_aux tb_kapT hJ).congr' fun C => ?_
  congr 1
  rw [Config.sigma, Config.sigP, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [C.kj_eq (C.mem_ixs.1 hj).2]; ring

theorem isO_sigM_sub (hJ : ∀ C, J C ⊆ Ici (C.τ 0)) :
    IsO (fr4 J 1) (fun C => (lift 0 (C.sigma * C.kapiT - C.sigM) : SF (Pt 4) ℝ)) (Wt (-1) wp) := by
  refine (isO_sig_sub_aux tb_kapiT hJ).congr' fun C => ?_
  congr 1
  rw [Config.sigma, Config.sigM, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [C.kj_eq (C.mem_ixs.1 hj).2]
  change d1 (C.sj j) * (C.kapiT - const (C.kapT (C.τ j))⁻¹) = _
  ring

end Classes

end MHD
