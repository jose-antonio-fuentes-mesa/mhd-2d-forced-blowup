/-
Section 6.1 of the paper: the pulses `s_j`, the numbers `κ_j`, and the weights `𝗐` and `𝗉`.
-/
import Mhd.Phase.Residual

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### The transition function -/

/-- The transition function `s`: `0` on `(-∞, 0]`, `1` on `[1, ∞)`. -/
def stF : SF ℝ ℝ := ⟨Real.smoothTransition, Real.smoothTransition.contDiff⟩

theorem stF_zero {x : ℝ} (h : x ≤ 0) : stF x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem stF_one {x : ℝ} (h : 1 ≤ x) : stF x = 1 := Real.smoothTransition.one_of_one_le h
theorem stF_nonneg (x : ℝ) : 0 ≤ stF x := Real.smoothTransition.nonneg x
theorem stF_le_one (x : ℝ) : stF x ≤ 1 := Real.smoothTransition.le_one x

/-- The iterated derivative of a function of one variable. -/
abbrev itd {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (f : SF ℝ 𝕜) : SF ℝ 𝕜 := (fun h : SF ℝ 𝕜 => d1 h)^[n] f

theorem itd_succ {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (f : SF ℝ 𝕜) : itd (n + 1) f = d1 (itd n f) :=
  Function.iterate_succ_apply' _ _ _
theorem itd_succ' {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (f : SF ℝ 𝕜) : itd (n + 1) f = itd n (d1 f) :=
  Function.iterate_succ_apply _ _ _

theorem itd_congr {𝕜 : Type*} [RCLike 𝕜] {f g : SF ℝ 𝕜} {x : ℝ} (h : ⇑f =ᶠ[𝓝 x] ⇑g) (n : ℕ) :
    ⇑(itd n f) =ᶠ[𝓝 x] ⇑(itd n g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [itd_succ, itd_succ]; exact D_congr_of_eventuallyEq ih _

theorem itd_const_succ {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : 𝕜) : itd (n + 1) (const c) = 0 := by
  rw [itd_succ', d1, D_const]
  induction n with
  | zero => rfl
  | succ n ih => rw [itd_succ, ih, map_zero]

theorem itd_add {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (f g : SF ℝ 𝕜) : itd n (f + g) = itd n f + itd n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [itd_succ, ih, map_add, itd_succ, itd_succ]

theorem itd_sum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → SF ℝ 𝕜) :
    itd n (∑ i ∈ s, f i) = ∑ i ∈ s, itd n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [itd_succ, ih, map_sum]; simp only [itd_succ]

theorem itd_const_mul {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : 𝕜) (f : SF ℝ 𝕜) :
    itd n (const c * f) = const c * itd n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [itd_succ, ih, itd_succ, d1, D_mul, D_const, mul_zero, add_zero]

/-- The Leibniz rule, as a bound. -/
theorem norm_itd_mul_le {𝕜 : Type*} [RCLike 𝕜] {f g : SF ℝ 𝕜} {t A B c : ℝ} {n : ℕ} (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hf : ∀ a ≤ n, ‖itd a f t‖ ≤ A * c ^ a) (hg : ∀ b ≤ n, ‖itd b g t‖ ≤ B * c ^ b) :
    ‖itd n (f * g) t‖ ≤ 2 ^ n * A * B * c ^ n := by
  induction n generalizing f g A B with
  | zero =>
    have h1 := hf 0 le_rfl
    have h2 := hg 0 le_rfl
    change ‖f t‖ ≤ _ at h1
    change ‖g t‖ ≤ _ at h2
    change ‖f t * g t‖ ≤ _
    rw [pow_zero, mul_one] at h1 h2
    rw [norm_mul, pow_zero, pow_zero, one_mul, mul_one]
    gcongr
  | succ n ih =>
    have h1 : itd (n + 1) (f * g) = itd n (d1 f * g) + itd n (f * d1 g) := by
      rw [itd_succ', ← itd_add]
      congr 1
      rw [d1, D_mul]; ring
    have k1 := ih (f := d1 f) (g := g) (A := A * c) (B := B) (by positivity)
      (fun a ha => by rw [← itd_succ']; exact (hf (a + 1) (by omega)).trans (le_of_eq (by ring)))
      (fun b hb => hg b (by omega))
    have k2 := ih (f := f) (g := d1 g) (A := A) (B := B * c) hA
      (fun a ha => hf a (by omega))
      (fun b hb => by rw [← itd_succ']; exact (hg (b + 1) (by omega)).trans (le_of_eq (by ring)))
    rw [h1, coe_add, Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))

theorem itd_stF_zero {n : ℕ} {x : ℝ} (hx : x < 0 ∨ 1 < x) : itd (n + 1) stF x = 0 := by
  rcases hx with h | h
  · have : ⇑stF =ᶠ[𝓝 x] ⇑(const 0 : SF ℝ ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy using stF_zero hy.le
    rw [(itd_congr this (n + 1)).eq_of_nhds, itd_const_succ]; rfl
  · have : ⇑stF =ᶠ[𝓝 x] ⇑(const 1 : SF ℝ ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy using stF_one hy.le
    rw [(itd_congr this (n + 1)).eq_of_nhds, itd_const_succ]; rfl

/-- All the derivatives of the transition function are bounded. -/
theorem exists_bound_stF (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |itd n stF x| ≤ B := by
  cases n with
  | zero => exact ⟨1, zero_le_one, fun x => by
      change |stF x| ≤ 1
      rw [abs_of_nonneg (stF_nonneg x)]; exact stF_le_one x⟩
  | succ n =>
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (itd (n + 1) stF).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [itd_stF_zero (by
        by_contra h
        rw [not_or, not_lt, not_lt] at h
        exact hx h), abs_zero]
      exact le_max_right _ _

/-- The function `s(a (t - τ) + b)`. -/
def stA (a τ b : ℝ) : SF ℝ ℝ := comp (fun t => a * (t - τ) + b) (by fun_prop) stF

theorem stA_apply (a τ b t : ℝ) : stA a τ b t = stF (a * (t - τ) + b) := rfl

theorem d1_comp_affine (a τ b : ℝ) (f : SF ℝ ℝ) :
    d1 (comp (fun t => a * (t - τ) + b) (by fun_prop) f) =
      const a * comp (fun t => a * (t - τ) + b) (by fun_prop) (d1 f) := by
  ext t
  rw [d1_apply]
  have h1 : HasDerivAt (fun t : ℝ => a * (t - τ) + b) a t := by
    simpa using ((hasDerivAt_id' t).sub_const τ).const_mul a |>.add_const b
  have h2 := (f.hasDerivAt (a * (t - τ) + b)).scomp t h1
  have h3 : deriv (⇑(comp (fun t => a * (t - τ) + b) (by fun_prop) f)) t = _ := h2.deriv
  rw [h3]; rfl

theorem itd_stA (a τ b : ℝ) (n : ℕ) : itd n (stA a τ b) =
    const (a ^ n) * comp (fun t => a * (t - τ) + b) (by fun_prop) (itd n stF) := by
  induction n with
  | zero => rw [pow_zero, map_one, one_mul]; rfl
  | succ n ih =>
    rw [itd_succ, ih, d1, D_mul, D_const, mul_zero, add_zero]
    have := d1_comp_affine a τ b (itd n stF)
    rw [d1] at this
    rw [this, itd_succ, ← mul_assoc, ← map_mul, pow_succ]; rfl

namespace Config

variable {k : ℕ} (C : Config k)

/-! ### The numbers `κ_j` and the weight `𝗐` -/

/-- `κ_j = κ(τ_j)` for `j ≤ 2N`; `κ_{2N+1} = κ_{2N} = 1`. -/
def kj (j : ℕ) : ℝ := C.kapT (C.τ (min j (2 * C.N)))

theorem kj_pos (j : ℕ) : 0 < C.kj j := C.kapT_pos _
theorem kj_le (j : ℕ) : C.kj j ≤ 2 * C.L ^ 2 := C.kapT_le _
theorem kj_inv_le (j : ℕ) : (C.kj j)⁻¹ ≤ 2 * C.L ^ 2 := C.kapT_inv_le _
theorem kj_eq {j : ℕ} (h : j ≤ 2 * C.N) : C.kj j = C.kapT (C.τ j) := by rw [kj, min_eq_left h]

theorem kj_last {j : ℕ} (h : 2 * C.N ≤ j) : C.kj j = 1 := by
  have h1 : ∀ i j, C.Ψ i j (C.τ (2 * C.N)) = if i = j then 1 else 0 := C.lin.init
  rw [kj, min_eq_right h, kapT_apply, h1, h1]
  simp

/-- `max(1, κ_i/κ_{i+1})`. -/
def rho (i : ℕ) : ℝ := max 1 (C.kj i / C.kj (i + 1))

theorem one_le_rho (i : ℕ) : 1 ≤ C.rho i := le_max_left _ _
theorem rho_pos (i : ℕ) : 0 < C.rho i := zero_lt_one.trans_le (C.one_le_rho i)

/-- The numbers `𝗐_j` of (6.3). -/
def wj (j : ℕ) : ℝ := ∏ i ∈ Finset.Ico j (2 * C.N), (C.rho i)⁻¹

theorem wj_pos (j : ℕ) : 0 < C.wj j := Finset.prod_pos fun i _ => inv_pos.2 (C.rho_pos i)

theorem wj_last {j : ℕ} (h : 2 * C.N ≤ j) : C.wj j = 1 := by
  rw [wj, Finset.Ico_eq_empty_of_le h, Finset.prod_empty]

theorem wj_succ {j : ℕ} (h : j < 2 * C.N) : C.rho j * C.wj j = C.wj (j + 1) := by
  rw [wj, Finset.prod_eq_prod_Ico_succ_bot h, ← mul_assoc, mul_inv_cancel₀ (C.rho_pos j).ne', one_mul]
  rfl

/-- The weight `𝗐(t)` of (6.3). -/
def wf (t : ℝ) : ℝ := ∏ i ∈ Finset.Ico 1 (2 * C.N), if t ≤ C.τ i then (C.rho i)⁻¹ else 1

theorem wf_pos (t : ℝ) : 0 < C.wf t := Finset.prod_pos fun i _ => by
  split_ifs
  · exact inv_pos.2 (C.rho_pos i)
  · exact one_pos

theorem wf_le_one (t : ℝ) : C.wf t ≤ 1 := Finset.prod_le_one₀ (fun i _ => by
  split_ifs
  · exact (inv_pos.2 (C.rho_pos i)).le
  · exact zero_le_one) fun i _ => by
  split_ifs
  · exact inv_le_one_of_one_le₀ (C.one_le_rho i)
  · exact le_rfl

theorem wf_mono {t t' : ℝ} (h : t ≤ t') : C.wf t ≤ C.wf t' := by
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · split_ifs
    · exact (inv_pos.2 (C.rho_pos i)).le
    · exact zero_le_one
  · by_cases h1 : t' ≤ C.τ i
    · rw [ite_eq_left h1, ite_eq_left (h.trans h1)]
    · rw [ite_eq_right h1]
      split_ifs
      · exact inv_le_one_of_one_le₀ (C.one_le_rho i)
      · exact le_rfl

end Config

end MHD
