/-
The frames used for the profiles, which are functions of `(t, z₁, z₂, θ)`, and weights of the form
`Λ^a ς`, for which only the exponent `a` matters in the computations.
-/
import Mhd.Param.Operators

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The weight `Λ^a ς`. -/
def Wt (a : ℤ) (ς : Weight k n) : Weight k n := fun C p => C.Λ ^ a * ς C p

/-- The weight `1`. -/
def one1 : Weight k n := fun _ _ => 1

theorem Wt_one (a : ℤ) (C : Config k) (p : Pt n) : Wt a one1 C p = C.Λ ^ a := by simp [Wt, one1]

variable {𝓕 : Frame k n} {F G : Fam k n 𝕜} {ς : Weight k n} {a b d : ℤ}

theorem Λz_pos (C : Config k) (a : ℤ) : 0 < C.Λ ^ a := zpow_pos C.Λ_pos a

theorem Λz_le (C : Config k) {a b : ℤ} (h : a ≤ b) : C.Λ ^ a ≤ C.Λ ^ b :=
  zpow_le_zpow_right₀ C.one_le_Λ h

theorem Λz_add (C : Config k) (a b : ℤ) : C.Λ ^ (a + b) = C.Λ ^ a * C.Λ ^ b :=
  zpow_add₀ C.Λ_pos.ne' a b

/-- The weight `ς` is nonnegative on the region if some function is `O(Λ^a ς)`. -/
theorem IsO.wt_nonneg (h : IsO 𝓕 F (Wt a ς)) : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ ς C p := by
  filter_upwards [h.nonneg] with C hC p hp
  exact nonneg_of_mul_nonneg_right (hC p hp) (Λz_pos C a)

/-- Larger exponents. -/
theorem IsO.up (h : IsO 𝓕 F (Wt a ς)) (hab : a ≤ b) : IsO 𝓕 F (Wt b ς) := by
  refine h.mono (.of_le ?_)
  filter_upwards [h.wt_nonneg] with C hC p hp
  exact mul_le_mul_of_nonneg_right (Λz_le C hab) (hC p hp)

theorem IsO.of_eq (h : IsO 𝓕 F (Wt a ς)) (hab : a = b) : IsO 𝓕 F (Wt b ς) := hab ▸ h

/-- Another weight `ς`. -/
theorem IsO.wt_mono {ς' : Weight k n} (h : IsO 𝓕 F (Wt a ς)) (hω : WLe 𝓕 ς ς') :
    IsO 𝓕 F (Wt a ς') := by
  refine h.mono ?_
  obtain ⟨N, hN⟩ := hω
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  calc C.Λ ^ a * ς C p ≤ C.Λ ^ a * (C.L ^ N * ς' C p) :=
        mul_le_mul_of_nonneg_left (hC p hp) (Λz_pos C a).le
    _ = _ := by rw [Wt]; ring

/-- A coefficient `O(Λ^a)` times a function `O(Λ^b ς)`. -/
theorem IsO.coef_mul (hF : IsO 𝓕 F (Wt a one1)) (hG : IsO 𝓕 G (Wt b ς)) (h : a + b ≤ d) :
    IsO 𝓕 (fun C => F C * G C) (Wt d ς) := by
  have h1 : IsO 𝓕 (fun C => F C * G C) (Wt (a + b) ς) :=
    (hF.mul hG).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
      rw [Wt_one, Wt, Wt, Λz_add]; ring)))
  exact h1.up h

theorem IsO.mul_coef (hG : IsO 𝓕 G (Wt b ς)) (hF : IsO 𝓕 F (Wt a one1)) (h : a + b ≤ d) :
    IsO 𝓕 (fun C => G C * F C) (Wt d ς) :=
  (hF.coef_mul hG h).congr' fun _ => mul_comm _ _

/-- The product of two functions with weights. -/
theorem IsO.mul_wt {ς' ς'' : Weight k n} (hF : IsO 𝓕 F (Wt a ς)) (hG : IsO 𝓕 G (Wt b ς'))
    (hω : WLe 𝓕 (fun C p => ς C p * ς' C p) ς'') (h : a + b ≤ d) :
    IsO 𝓕 (fun C => F C * G C) (Wt d ς'') := by
  have h1 : IsO 𝓕 (fun C => F C * G C) (Wt (a + b) fun C p => ς C p * ς' C p) :=
    (hF.mul hG).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
      rw [Wt, Wt, Wt, Λz_add]; ring)))
  exact (h1.wt_mono hω).up h

/-- Constants of size `L^N Λ^a`. -/
theorem isO_const_wt {c : Config k → 𝕜} (h : ∃ N : ℕ, ∀ᶠ C in ev k, ‖c C‖ ≤ C.L ^ N * C.Λ ^ a) :
    IsO 𝓕 (fun C => const (c C)) (Wt a one1) := by
  obtain ⟨N, hN⟩ := h
  exact isO_const ⟨N, by filter_upwards [hN] with C hC p _; rw [Wt_one]; exact hC⟩

theorem isO_one : IsO 𝓕 (fun _ => (1 : SF (Pt n) 𝕜)) (Wt 0 one1) :=
  (isO_const_wt (c := fun _ => (1 : 𝕜)) ⟨0, by simp⟩).congr' fun C => map_one _

theorem isO_numeral (c : 𝕜) : IsO 𝓕 (fun _ => (const c : SF (Pt n) 𝕜)) (Wt 0 one1) := by
  refine isO_const_wt ⟨1, ?_⟩
  filter_upwards [ev_const_le_L ‖c‖] with C hC
  simpa using hC

theorem isO_zero_wt (hω : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ ς C p) :
    IsO 𝓕 (fun _ => (0 : SF (Pt n) 𝕜)) (Wt a ς) := by
  refine isO_zero ?_
  filter_upwards [hω] with C hC p hp
  exact mul_nonneg (Λz_pos C a).le (hC p hp)

theorem IsO.const_wt {c : Config k → 𝕜} (hF : IsO 𝓕 F (Wt b ς))
    (h : ∃ N : ℕ, ∀ᶠ C in ev k, ‖c C‖ ≤ C.L ^ N * C.Λ ^ a) (hd : a + b ≤ d) :
    IsO 𝓕 (fun C => const (c C) * F C) (Wt d ς) := (isO_const_wt h).coef_mul hF hd

theorem IsOn.congr {m : ℕ} {δ : Weight k n} (h : IsOn 𝓕 m F δ)
    (hFG : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(G C)) : IsOn 𝓕 m G δ :=
  fun w hw => (h w hw).congr hFG

/-! ### Frames for the profiles -/

/-- The region `{t ∈ J, |z₁|, |z₂| < 4}`; a derivative in time costs `Λ^s`. -/
def fr4 (J : Config k → Set ℝ) (s : ℕ) : Frame k 4 where
  R C := {p | p 0 ∈ J C ∧ |p 1| < 4 ∧ |p 2| < 4}
  cost C := ![C.Λ ^ s, 1, 1, 1]
  cost_pos C i := by
    fin_cases i
    · exact pow_pos C.Λ_pos s
    all_goals exact one_pos

variable {J J' : Config k → Set ℝ} {s s' : ℕ} {F G : Fam k 4 𝕜} {ς : Weight k 4}

theorem fr4_cost_zero (C : Config k) : (fr4 J s).cost C 0 = C.Λ ^ s := rfl
theorem fr4_cost_one (C : Config k) : (fr4 J s).cost C 1 = 1 := rfl
theorem fr4_cost_two (C : Config k) : (fr4 J s).cost C 2 = 1 := rfl
theorem fr4_cost_three (C : Config k) : (fr4 J s).cost C 3 = 1 := rfl

theorem mem_fr4 {C : Config k} {p : Pt 4} : p ∈ (fr4 J s).R C ↔ p 0 ∈ J C ∧ |p 1| < 4 ∧ |p 2| < 4 :=
  Iff.rfl

theorem fr4_one_le_cost (C : Config k) (i : Fin 4) : 1 ≤ (fr4 J s).cost C i := by
  fin_cases i
  · exact one_le_pow₀ C.one_le_Λ
  all_goals exact le_rfl

theorem IsO.pd0 (h : IsO (fr4 J s) F (Wt a ς)) (hd : a + s ≤ d) :
    IsO (fr4 J s) (fun C => SF.pd 0 (F C)) (Wt d ς) := by
  have h1 : IsO (fr4 J s) (fun C => SF.pd 0 (F C)) (Wt (a + s) ς) :=
    (h.pd 0).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
      rw [fr4_cost_zero, Wt, Wt, Λz_add, zpow_natCast]; ring)))
  exact h1.up hd

theorem IsO.pdz (h : IsO (fr4 J s) F (Wt a ς)) {i : Fin 4} (hi : i ≠ 0) :
    IsO (fr4 J s) (fun C => SF.pd i (F C)) (Wt a ς) := by
  have hc : ∀ C, (fr4 J s).cost C i = 1 := fun C => by fin_cases i <;> first | exact absurd rfl hi | rfl
  exact (h.pd i).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by rw [hc, one_mul])))

theorem IsO.mono_J (h : IsO (fr4 J s) F (Wt a ς)) (hJ : ∀ᶠ C in ev k, J' C ⊆ J C) (hs : s ≤ s') :
    IsO (fr4 J' s') F (Wt a ς) := by
  refine h.mono_frame ?_ (Eventually.of_forall fun C i => ?_)
  · filter_upwards [hJ] with C hC p hp
    exact ⟨hC hp.1, hp.2⟩
  · fin_cases i
    · exact pow_le_pow_right₀ C.one_le_Λ hs
    all_goals exact le_rfl

/-- The coordinates `z₁, z₂` are `O(1)`. -/
theorem isO_z {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    IsO (fr4 J s) (fun _ => (X i : SF (Pt 4) ℝ)) (Wt 0 one1) := by
  refine IsO.of_pd ?_ fun j => ?_
  · refine bd_nil_iff.2 ⟨2, Eventually.of_forall fun C p hp => ?_⟩
    have h4 : (4 : ℝ) ≤ C.L ^ 2 := by nlinarith [C.hL]
    rw [Wt_one, X_apply, Real.norm_eq_abs, zpow_zero, mul_one]
    rcases hi with rfl | rfl
    · exact hp.2.1.le.trans h4
    · exact hp.2.2.le.trans h4
  · have h1 : IsO (fr4 J s) (fun _ => (SF.pd j (X i) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
      by_cases hij : i = j
      · subst hij; exact isO_one.congr' fun C => (pd_X_self i).symm
      · exact (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)).congr'
          fun C => (pd_X_ne hij).symm
    refine h1.mono (.of_le (Eventually.of_forall fun C p _ => ?_))
    rw [Wt_one, zpow_zero, mul_one]
    exact fr4_one_le_cost C j

/-- Functions of time with derivatives of size `L^N`. -/
theorem isO_time {f : Config k → SF ℝ 𝕜}
    (hf : ∀ j : ℕ, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ t ∈ J C,
      ‖((fun h : SF ℝ 𝕜 => d1 h)^[j] (f C)) t‖ ≤ C.L ^ N) :
    IsO (fr4 J s) (fun C => (lift 0 (f C) : SF (Pt 4) 𝕜)) (Wt 0 one1) := by
  refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun j => ?_
  obtain ⟨N, hN⟩ := hf j
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  have h1 : 1 ≤ (fr4 J s).cost C 0 ^ j := one_le_pow₀ (fr4_one_le_cost C 0)
  have h2 : 0 < C.L ^ N := pow_pos C.L_pos N
  rw [Wt_one, zpow_zero, mul_one]
  exact (hC _ hp.1).trans (le_mul_of_one_le_left h2.le h1)

/-- Primitives in time of functions with weights that do not depend on time, on intervals of length
at most a power of `L`. -/
theorem IsO.prim0 {t₀ : Config k → ℝ} (h : IsO (fr4 J s) F (Wt a ς))
    (hJ : ∀ᶠ C in ev k, (J C).OrdConnected ∧ t₀ C ∈ J C)
    (hlen : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ t ∈ J C, |t - t₀ C| ≤ C.L ^ N)
    (hω : ∀ C p x, ς C (Function.update p 0 x) = ς C p) :
    IsO (fr4 J s) (fun C => SF.prim 0 (t₀ C) (F C)) (Wt a ς) := by
  have hW : ∀ C p x, Wt a ς C (Function.update p 0 x) = Wt a ς C p := fun C p x => by
    rw [Wt, Wt, hω]
  refine h.prim ?_ (Eventually.of_forall fun C p _ => ?_) ?_ ?_
  · filter_upwards [hJ] with C hC p hp x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_self]
      exact hC.1.uIcc_subset hC.2 hp.1 (uIoc_subset_uIcc hx)
    · rw [Function.update_of_ne (by decide)]; exact hp.2.1
    · rw [Function.update_of_ne (by decide)]; exact hp.2.2
  · simp only [hW]; exact intervalIntegrable_const
  · obtain ⟨N, hN⟩ := hlen
    refine ⟨N, ?_⟩
    filter_upwards [hN, h.nonneg] with C hC h0 p hp
    simp only [hW, intervalIntegral.integral_const, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (h0 p hp)]
    exact mul_le_mul_of_nonneg_right (hC _ hp.1) (h0 p hp)
  · refine .of_le ?_
    filter_upwards [h.nonneg] with C h0 p hp
    exact le_mul_of_one_le_left (h0 p hp) (fr4_one_le_cost C 0)

/-- The Hadamard lemma for the frames of the profiles. -/
theorem IsO.of_vanish' (hF : ∀ C, ∀ p : Pt 4, p 1 = 0 → p 2 = 0 → F C p = 0)
    (h1 : IsO (fr4 J s) (fun C => SF.pd 1 (F C)) (Wt a one1))
    (h2 : IsO (fr4 J s) (fun C => SF.pd 2 (F C)) (Wt a one1)) : IsO (fr4 J s) F (Wt a one1) := by
  refine IsO.of_vanish hF h1 h2 (fun C => ⟨le_rfl, le_rfl⟩) fun C p hp => ⟨hp.2.1.le, hp.2.2.le, ?_⟩
  intro x hx
  refine ⟨⟨hp.1, ?_, ?_⟩, by rw [Wt_one, Wt_one]⟩
  · change |x * p 1| < 4
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans_lt hp.2.1
  · change |x * p 2| < 4
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans_lt hp.2.2

end MHD
