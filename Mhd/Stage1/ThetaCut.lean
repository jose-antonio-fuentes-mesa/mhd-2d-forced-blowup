/-
Cut-off functions in `θ` at the scale `L`, and further closure properties of the classes: reflections,
primitives in time with the weight `𝗉𝗐`.
-/
import Mhd.Stage1.Control

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The cut-off function `χ_c`: `1` if `|θ| ≤ L - 1` and `0` if `|θ| ≥ L`. -/
def chic (L : ℝ) : SF ℝ ℝ := stA (-1) 0 L * stA 1 0 L

theorem chic_apply (L θ : ℝ) : chic L θ = stF (L - θ) * stF (L + θ) := by
  change stF (-1 * (θ - 0) + L) * stF (1 * (θ - 0) + L) = _
  congr 2 <;> ring

theorem chic_one {L θ : ℝ} (h : |θ| ≤ L - 1) : chic L θ = 1 := by
  rw [abs_le] at h
  rw [chic_apply, stF_one (by linarith), stF_one (by linarith), one_mul]

theorem chic_zero {L θ : ℝ} (h : L ≤ |θ|) : chic L θ = 0 := by
  rw [chic_apply]
  rcases le_abs.1 h with h | h
  · rw [stF_zero (by linarith), zero_mul]
  · rw [stF_zero (x := L + θ) (by linarith), mul_zero]

theorem chic_neg (L θ : ℝ) : chic L (-θ) = chic L θ := by
  rw [chic_apply, chic_apply, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- The derivatives of the cut-off are bounded independently of `L`. -/
theorem exists_bound_chic (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a ≤ n, ∀ L θ, ‖itd a (chic L) θ‖ ≤ B := by
  choose B hB0 hB using exists_bound_stF
  set M := ∑ a ∈ Finset.range (n + 1), B a with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ => hB0 a
  refine ⟨2 ^ n * M * M, by positivity, fun a ha L θ => ?_⟩
  have h1 : ∀ (c : ℝ), |c| = 1 → ∀ b ≤ a, ‖itd b (stA c 0 L) θ‖ ≤ M * 1 ^ b := by
    intro c hc b hb
    rw [itd_stA]
    change ‖c ^ b * itd b stF _‖ ≤ _
    rw [norm_mul, norm_pow, Real.norm_eq_abs, hc, one_pow, one_mul, mul_one]
    exact (hB b _).trans (Finset.single_le_sum (f := B) (fun i _ => hB0 i)
      (Finset.mem_range.2 (by omega)))
  have h2 := norm_itd_mul_le (f := stA (-1) 0 L) (g := stA 1 0 L) (t := θ) (n := a) hM0 zero_le_one
    (h1 (-1) (by norm_num)) (h1 1 (by norm_num))
  rw [one_pow, mul_one] at h2
  refine h2.trans ?_
  have : (2 : ℝ) ^ a ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) ha
  gcongr

section Classes

variable {k : ℕ} {s : ℕ} {J : Config k → Set ℝ} {ς : Weight k 4} {a : ℤ} {F : Fam k 4 ℂ}

/-- Functions of `θ` with bounds on `|θ| ≤ L`, multiplied by the cut-off. -/
theorem isO_mul_chic {f : Config k → SF ℝ ℝ}
    (hf : ∀ n, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ θ, |θ| ≤ C.L → |itd n (f C) θ| ≤ C.L ^ N) :
    IsO (fr4 J s) (fun C => (lift 3 (f C * chic C.L) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
  refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun n => ?_
  obtain ⟨B, hB0, hB⟩ := exists_bound_chic n
  choose N hN using hf
  have hev : ∀ᶠ C in ev k, ∀ b ∈ Finset.range (n + 1), ∀ θ, |θ| ≤ C.L →
      |itd b (f C) θ| ≤ C.L ^ (∑ b ∈ Finset.range (n + 1), N b) := by
    rw [Finset.eventually_all]
    intro b hb
    filter_upwards [hN b] with C hC θ hθ
    exact (hC θ hθ).trans (pow_le_pow_right₀ C.one_le_L
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hb))
  set M := ∑ b ∈ Finset.range (n + 1), N b
  refine ⟨n + M + 1, ?_⟩
  filter_upwards [hev, ev_const_le_L B] with C h1 h2 p hp
  have L0 := C.L_pos
  have hL := C.hL
  have hc : (fr4 (k := k) J s).cost C 3 = 1 := rfl
  rw [hc, one_pow, one_mul, Wt_one, zpow_zero, mul_one]
  by_cases hθ : |p 3| ≤ C.L
  · have h3 := norm_itd_mul_le (f := f C) (g := chic C.L) (t := p 3) (n := n) (A := C.L ^ M) (B := B)
      (c := 1) (by positivity) zero_le_one
      (fun a ha => by rw [one_pow, mul_one]; exact h1 a (Finset.mem_range.2 (by omega)) _ hθ)
      (fun b hb => by rw [one_pow, mul_one]; exact hB b hb _ _)
    rw [one_pow, mul_one] at h3
    refine h3.trans ?_
    calc 2 ^ n * C.L ^ M * B ≤ C.L ^ n * C.L ^ M * C.L := by gcongr
      _ = _ := by rw [pow_add, pow_add, pow_one]
  · rw [not_le] at hθ
    have e : ⇑(f C * chic C.L) =ᶠ[𝓝 (p 3)] ⇑(const 0 : SF ℝ ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hθ] with θ h
      change f C θ * chic C.L θ = 0
      rw [chic_zero (le_of_lt h), mul_zero]
    rw [(itd_congr e n).eq_of_nhds]
    have : itd n (const 0 : SF ℝ ℝ) (p 3) = 0 := by
      cases n with
      | zero => rfl
      | succ n => rw [itd_const_succ]; rfl
    rw [this, norm_zero]; positivity

theorem isO_chic : IsO (fr4 J s) (fun C => (lift 3 (chic C.L) : SF (Pt 4) ℝ)) (Wt 0 one1) :=
  (isO_mul_chic (f := fun _ => 1) fun n => ⟨0, Eventually.of_forall fun C θ _ => by
    cases n with
    | zero => change |(1 : ℝ)| ≤ _; simp
    | succ n =>
      have : itd (n + 1) (1 : SF ℝ ℝ) = 0 := by rw [← map_one const, itd_const_succ]
      rw [this]; simp⟩).congr' fun C => by rw [one_mul]

/-- The function `θ`. -/
def idF : SF ℝ ℝ := ⟨fun x => x, contDiff_id⟩

theorem d1_idF : d1 idF = 1 := by
  ext x; rw [d1_apply]
  exact (hasDerivAt_id' x).deriv

/-- `θ²χ_c` is `O(1)`. -/
theorem isO_sq_chic : IsO (fr4 J s) (fun C => (lift 3 (idF * idF * chic C.L) : SF (Pt 4) ℝ))
    (Wt 0 one1) := by
  refine isO_mul_chic fun n => ⟨2 * n + 4, Eventually.of_forall fun C θ hθ => ?_⟩
  have L0 := C.L_pos
  have hL := C.hL
  have h1 : ∀ b ≤ n, ‖itd b idF θ‖ ≤ C.L * 1 ^ b := by
    intro b _
    rw [one_pow, mul_one]
    rcases b with _ | _ | b
    · exact hθ
    · rw [itd_succ', d1_idF]
      change ‖(1 : ℝ)‖ ≤ _
      rw [norm_one]; linarith
    · have : itd (b + 1 + 1) idF = 0 := by
        rw [itd_succ', d1_idF, ← map_one const, itd_const_succ]
      rw [this]; simpa using L0.le
  have h2 := norm_itd_mul_le L0.le zero_le_one h1 h1
  rw [one_pow, mul_one] at h2
  refine h2.trans ?_
  calc 2 ^ n * C.L * C.L ≤ C.L ^ n * C.L * C.L := by gcongr
    _ = C.L ^ (n + 2) := by ring
    _ ≤ _ := pow_le_pow_right₀ C.one_le_L (by omega)

/-! ### Reflections -/

theorem pdw_rfl4 (F : Prof) (w : List (Fin 4)) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ pdw w (rfl4 F) = const ε * rfl4 (pdw w F) := by
  induction w with
  | nil => exact ⟨1, norm_one, by rw [map_one, one_mul]; rfl⟩
  | cons i w ih =>
    obtain ⟨ε, hε, h⟩ := ih
    by_cases hi : i = 0
    · subst hi
      refine ⟨ε, hε, ?_⟩
      rw [pdw_cons, h, pd_mul, pd_const, mul_zero, add_zero, pd0_rfl4, pdw_cons]
    · refine ⟨-ε, by rw [norm_neg, hε], ?_⟩
      rw [pdw_cons, h, pd_mul, pd_const, mul_zero, add_zero, pd_rfl4_ne _ hi, pdw_cons, map_neg]; ring

theorem IsO.rfl4 (h : IsO (fr4 J s) F (Wt a ς)) (hς : ∀ C p, ς C (Config.refl4 p) = ς C p) :
    IsO (fr4 J s) (fun C => MHD.rfl4 (F C)) (Wt a ς) := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C h1 p hp
  obtain ⟨ε, hε, e⟩ := pdw_rfl4 (F C) w
  have hp' : Config.refl4 p ∈ (fr4 J s).R C := by
    refine ⟨hp.1, ?_, ?_⟩
    · change |-p 1| < 4; rw [abs_neg]; exact hp.2.1
    · change |-p 2| < 4; rw [abs_neg]; exact hp.2.2
  rw [e, coe_mul, Pi.mul_apply, const_apply, norm_mul, hε, one_mul, rfl4_apply]
  refine (h1 _ hp').trans (le_of_eq ?_)
  rw [Wt, Wt, hς]

theorem TimeW.refl (h : TimeW ς) (C : Config k) (p : Pt 4) : ς C (Config.refl4 p) = ς C p :=
  h C _ _ rfl

/-! ### Primitives in time from `τ₀` -/

theorem intervalIntegrable_pw (C : Config k) (a b : ℝ) :
    IntervalIntegrable (fun t => C.pf t * C.wf t) volume a b := by
  have h1 := C.intervalIntegrable_pf a b
  refine h1.mono_fun ((intervalIntegrable_iff.1 h1).aestronglyMeasurable.mul ?_) (Eventually.of_forall fun t => ?_)
  · exact (Monotone.measurable fun t t' h => C.wf_mono h).aestronglyMeasurable
  · change ‖C.pf t * C.wf t‖ ≤ ‖C.pf t‖
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (C.wf_pos t).le]; exact C.wf_le_one t

/-- `∫ 𝗉𝗐 ≤ L 𝗐`. -/
theorem IsO.primJ1 (h : IsO (fr4 J1 1) F (Wt a wpw)) :
    IsO (fr4 J1 1) (fun C => SF.prim 0 (C.τ 0) (F C)) (Wt a ww) := by
  have hup : ∀ (p : Pt 4) (x : ℝ), (Function.update p 0 x) 0 = x := fun p x => Function.update_self _ _ _
  refine h.prim (Eventually.of_forall fun C p hp s hs => ?_) (Eventually.of_forall fun C p _ => ?_) ?_ ?_
  · rw [uIoc_of_le hp.1.1] at hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hup]; exact ⟨hs.1.le, hs.2.trans_lt hp.1.2⟩
    · rw [Function.update_of_ne (by decide)]; exact hp.2.1
    · rw [Function.update_of_ne (by decide)]; exact hp.2.2
  · have := (intervalIntegrable_pw C (C.τ 0) (p 0)).const_mul (C.Λ ^ a)
    refine this.congr fun s _ => ?_
    change C.Λ ^ a * (C.pf s * C.wf s) = C.Λ ^ a * (C.pf (Function.update p 0 s 0) * C.wf (Function.update p 0 s 0))
    rw [hup]
  · refine ⟨1, ?_⟩
    filter_upwards [ev_integral_pf (k := k)] with C hC p hp
    have h0 := hp.1.1
    have hz := Λz_pos C a
    have hw := C.wf_pos (p 0)
    have e : ∫ s in C.τ 0..p 0, Wt a wpw C (Function.update p 0 s) =
        C.Λ ^ a * ∫ s in C.τ 0..p 0, C.pf s * C.wf s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      change C.Λ ^ a * (C.pf (Function.update p 0 s 0) * C.wf (Function.update p 0 s 0)) = _
      rw [hup]
    have h1 : ∫ s in C.τ 0..p 0, C.pf s * C.wf s ≤ C.L * C.wf (p 0) := by
      calc _ ≤ ∫ s in C.τ 0..p 0, C.pf s * C.wf (p 0) := by
            refine intervalIntegral.integral_mono_on h0 (intervalIntegrable_pw C _ _)
              ((C.intervalIntegrable_pf _ _).mul_const _) fun s hs => ?_
            exact mul_le_mul_of_nonneg_left (C.wf_mono hs.2) (C.pf_pos s).le
        _ = (∫ s in C.τ 0..p 0, C.pf s) * C.wf (p 0) := intervalIntegral.integral_mul_const _ _
        _ ≤ _ := by gcongr; exact hC _ hp.1
    have h2 : 0 ≤ ∫ s in C.τ 0..p 0, C.pf s * C.wf s :=
      intervalIntegral.integral_nonneg h0 fun s _ => (mul_pos (C.pf_pos s) (C.wf_pos s)).le
    rw [e, abs_mul, abs_of_pos hz, abs_of_nonneg h2, pow_one, Wt, ww]
    calc _ ≤ C.Λ ^ a * (C.L * C.wf (p 0)) := by gcongr
      _ = _ := by ring
  · refine (wle_wpw_ww a).trans (.of_le (Eventually.of_forall fun C p _ => le_of_eq ?_))
    rw [fr4_cost_zero, Wt, Wt, Λz_add, zpow_one, pow_one]; ring

end Classes

end MHD
