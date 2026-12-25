/-
Definition 3.2 of the paper: the classes `O(δ)`.

`IsO 𝓕 F δ` says that for every word `w` of partial derivatives there is an integer `N`, independent of
the configuration, such that eventually `|∂^w F| ≤ cost(w) L^N δ` on the region of `𝓕`.  The *cost* of a
derivative is `Λ` for `∂ₜ` in the first stage and `Λ^150` in the second one, and `1` for the other
variables; so the condition is the one of the paper for the fields `Λ⁻¹∂ₜ, ∂_z, ∂_θ`.
-/
import Mhd.Param.Config

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- A region, and the cost of a derivative in each variable, for every configuration. -/
structure Frame (k n : ℕ) where
  R : Config k → Set (Pt n)
  cost : Config k → Fin n → ℝ
  cost_pos : ∀ C i, 0 < cost C i

/-- A weight: a function of the configuration and of the point. -/
abbrev Weight (k n : ℕ) := Config k → Pt n → ℝ

/-- A family of functions, one for each configuration. -/
abbrev Fam (k n : ℕ) (𝕜 : Type*) [RCLike 𝕜] := Config k → SF (Pt n) 𝕜

/-- The cost of a word of derivatives. -/
def wcost (c : Fin n → ℝ) (w : List (Fin n)) : ℝ := (w.map c).prod

@[simp] theorem wcost_nil (c : Fin n → ℝ) : wcost c [] = 1 := rfl

@[simp] theorem wcost_cons (c : Fin n → ℝ) (i : Fin n) (w : List (Fin n)) :
    wcost c (i :: w) = c i * wcost c w := by simp [wcost]

theorem wcost_append (c : Fin n → ℝ) (w w' : List (Fin n)) :
    wcost c (w ++ w') = wcost c w * wcost c w' := by simp [wcost]

theorem wcost_pos {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (w : List (Fin n)) : 0 < wcost c w := by
  induction w with
  | nil => simp
  | cons i w ih => rw [wcost_cons]; exact mul_pos (hc i) ih

theorem wcost_mono {c c' : Fin n → ℝ} (hc : ∀ i, 0 < c i) (h : ∀ i, c i ≤ c' i) (w : List (Fin n)) :
    wcost c w ≤ wcost c' w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wcost_cons, wcost_cons]
    exact mul_le_mul (h i) ih (wcost_pos hc w).le ((hc i).le.trans (h i))

/-- The bound for one word of derivatives. -/
def Bd (𝓕 : Frame k n) (w : List (Fin n)) (F : Fam k n 𝕜) (δ : Weight k n) : Prop :=
  ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ‖pdw w (F C) p‖ ≤ wcost (𝓕.cost C) w * C.L ^ N * δ C p

/-- The bounds for the words of length at most `m`. -/
def IsOn (𝓕 : Frame k n) (m : ℕ) (F : Fam k n 𝕜) (δ : Weight k n) : Prop :=
  ∀ w : List (Fin n), w.length ≤ m → Bd 𝓕 w F δ

/-- **Definition 3.2.** `F = O(δ)` on the region of `𝓕` with respect to the fields of `𝓕`. -/
def IsO (𝓕 : Frame k n) (F : Fam k n 𝕜) (δ : Weight k n) : Prop := ∀ w, Bd 𝓕 w F δ

/-- `δ ≤ L^N δ'` eventually on the region, for some `N`. -/
def WLe (𝓕 : Frame k n) (δ δ' : Weight k n) : Prop :=
  ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, δ C p ≤ C.L ^ N * δ' C p

variable {𝓕 : Frame k n} {F G : Fam k n 𝕜} {δ δ' : Weight k n} {m : ℕ}

theorem IsO.isOn (h : IsO 𝓕 F δ) (m : ℕ) : IsOn 𝓕 m F δ := fun w _ => h w

theorem isO_iff_forall_isOn : IsO 𝓕 F δ ↔ ∀ m, IsOn 𝓕 m F δ :=
  ⟨fun h m => h.isOn m, fun h w => h w.length w le_rfl⟩

theorem IsOn.of_le (h : IsOn 𝓕 m F δ) {m' : ℕ} (hm : m' ≤ m) : IsOn 𝓕 m' F δ :=
  fun w hw => h w (hw.trans hm)

/-- The weight is nonnegative where the bound holds. -/
theorem Bd.nonneg {w : List (Fin n)} (h : Bd 𝓕 w F δ) :
    ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ δ C p := by
  obtain ⟨N, hN⟩ := h
  filter_upwards [hN] with C hC p hp
  have h1 := (norm_nonneg _).trans (hC p hp)
  have h2 : 0 < wcost (𝓕.cost C) w * C.L ^ N :=
    mul_pos (wcost_pos (𝓕.cost_pos C) w) (pow_pos C.L_pos _)
  exact nonneg_of_mul_nonneg_right h1 h2

theorem Bd.mono {w : List (Fin n)} (h : Bd 𝓕 w F δ) (hδ : WLe 𝓕 δ δ') : Bd 𝓕 w F δ' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := hδ
  refine ⟨N + N', ?_⟩
  filter_upwards [hN, hN'] with C hC hC' p hp
  have h2 : 0 ≤ wcost (𝓕.cost C) w * C.L ^ N :=
    (mul_pos (wcost_pos (𝓕.cost_pos C) w) (pow_pos C.L_pos _)).le
  calc _ ≤ wcost (𝓕.cost C) w * C.L ^ N * δ C p := hC p hp
    _ ≤ wcost (𝓕.cost C) w * C.L ^ N * (C.L ^ N' * δ' C p) := mul_le_mul_of_nonneg_left (hC' p hp) h2
    _ = _ := by rw [pow_add]; ring

theorem IsOn.mono (h : IsOn 𝓕 m F δ) (hδ : WLe 𝓕 δ δ') : IsOn 𝓕 m F δ' :=
  fun w hw => (h w hw).mono hδ

theorem IsO.mono (h : IsO 𝓕 F δ) (hδ : WLe 𝓕 δ δ') : IsO 𝓕 F δ' := fun w => (h w).mono hδ

theorem WLe.of_le (h : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, δ C p ≤ δ' C p) : WLe 𝓕 δ δ' :=
  ⟨0, by filter_upwards [h] with C hC p hp; simpa using hC p hp⟩

theorem WLe.refl (δ : Weight k n) : WLe 𝓕 δ δ := .of_le (Eventually.of_forall fun _ _ _ => le_rfl)

theorem WLe.trans {δ'' : Weight k n} (h : WLe 𝓕 δ δ') (h' : WLe 𝓕 δ' δ'') : WLe 𝓕 δ δ'' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨N + N', ?_⟩
  filter_upwards [hN, hN'] with C hC hC' p hp
  calc _ ≤ C.L ^ N * δ' C p := hC p hp
    _ ≤ C.L ^ N * (C.L ^ N' * δ'' C p) := mul_le_mul_of_nonneg_left (hC' p hp) (pow_pos C.L_pos _).le
    _ = _ := by rw [pow_add]; ring

theorem Bd.congr {w : List (Fin n)} (h : Bd 𝓕 w F δ)
    (hFG : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(G C)) : Bd 𝓕 w G δ := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [hN, hFG] with C hC hC' p hp
  rw [← (pdw_congr_of_eventuallyEq (hC' p hp) w).eq_of_nhds]
  exact hC p hp

theorem IsO.congr (h : IsO 𝓕 F δ) (hFG : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(G C)) :
    IsO 𝓕 G δ := fun w => (h w).congr hFG

theorem IsO.congr' (h : IsO 𝓕 F δ) (hFG : ∀ C, F C = G C) : IsO 𝓕 G δ := by
  rw [← funext hFG]; exact h

theorem IsOn.congr' (h : IsOn 𝓕 m F δ) (hFG : ∀ C, F C = G C) : IsOn 𝓕 m G δ := by
  rw [← funext hFG]; exact h

/-- The class on a smaller region, or with derivatives that cost more. -/
theorem IsO.mono_frame {𝓕' : Frame k n} (h : IsO 𝓕 F δ) (hR : ∀ᶠ C in ev k, 𝓕'.R C ⊆ 𝓕.R C)
    (hc : ∀ᶠ C in ev k, ∀ i, 𝓕.cost C i ≤ 𝓕'.cost C i) : IsO 𝓕' F δ := by
  intro w
  have h0 := (h w).nonneg
  obtain ⟨N, hN⟩ := h w
  refine ⟨N, ?_⟩
  filter_upwards [hN, hR, hc, h0] with C h1 h2 h3 h4 p hp
  refine (h1 p (h2 hp)).trans ?_
  have := h4 p (h2 hp)
  have := wcost_mono (𝓕.cost_pos C) h3 w
  have := (pow_pos C.L_pos N).le
  gcongr

/-- Bounds on two regions give a bound on a region contained in the union. -/
theorem IsO.union {𝓕₁ 𝓕₂ : Frame k n} (h₁ : IsO 𝓕₁ F δ) (h₂ : IsO 𝓕₂ F δ)
    (hR : ∀ᶠ C in ev k, 𝓕.R C ⊆ 𝓕₁.R C ∪ 𝓕₂.R C) (hc₁ : ∀ C, 𝓕₁.cost C = 𝓕.cost C)
    (hc₂ : ∀ C, 𝓕₂.cost C = 𝓕.cost C) : IsO 𝓕 F δ := by
  intro w
  have n1 := (h₁ w).nonneg
  have n2 := (h₂ w).nonneg
  obtain ⟨N, hN⟩ := h₁ w
  obtain ⟨N', hN'⟩ := h₂ w
  refine ⟨max N N', ?_⟩
  filter_upwards [hN, hN', hR, n1, n2] with C h1 h2 h3 h4 h5 p hp
  have hw := (wcost_pos (𝓕.cost_pos C) w).le
  have e1 : C.L ^ N ≤ C.L ^ max N N' := pow_le_pow_right₀ C.one_le_L (le_max_left _ _)
  have e2 : C.L ^ N' ≤ C.L ^ max N N' := pow_le_pow_right₀ C.one_le_L (le_max_right _ _)
  rcases h3 hp with hp' | hp'
  · refine (h1 p hp').trans ?_
    have := h4 p hp'
    rw [hc₁]; gcongr
  · refine (h2 p hp').trans ?_
    have := h5 p hp'
    rw [hc₂]; gcongr

/-! ### Recursion on the number of derivatives -/

/-- The class of a derivative. -/
theorem IsO.pd (h : IsO 𝓕 F δ) (i : Fin n) :
    IsO 𝓕 (fun C => SF.pd i (F C)) (fun C p => 𝓕.cost C i * δ C p) := by
  intro w
  obtain ⟨N, hN⟩ := h (w ++ [i])
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  have h1 := hC p hp
  rw [pdw_append, pdw_singleton, wcost_append, wcost_cons, wcost_nil, mul_one] at h1
  exact h1.trans (le_of_eq (by ring))

theorem IsOn.pd (h : IsOn 𝓕 (m + 1) F δ) (i : Fin n) :
    IsOn 𝓕 m (fun C => SF.pd i (F C)) (fun C p => 𝓕.cost C i * δ C p) := by
  intro w hw
  obtain ⟨N, hN⟩ := h (w ++ [i]) (by simpa using hw)
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  have h1 := hC p hp
  rw [pdw_append, pdw_singleton, wcost_append, wcost_cons, wcost_nil, mul_one] at h1
  exact h1.trans (le_of_eq (by ring))

/-- To bound `m + 1` derivatives of `F` it is enough to bound `F` and `m` derivatives of its partial
derivatives. -/
theorem IsOn.succ (h0 : Bd 𝓕 [] F δ)
    (h : ∀ i, IsOn 𝓕 m (fun C => SF.pd i (F C)) (fun C p => 𝓕.cost C i * δ C p)) :
    IsOn 𝓕 (m + 1) F δ := by
  intro w hw
  rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
  · exact h0
  · obtain ⟨N, hN⟩ := h i w' (by simpa using hw)
    refine ⟨N, ?_⟩
    filter_upwards [hN] with C hC p hp
    have h1 := hC p hp
    rw [List.concat_eq_append, pdw_append, pdw_singleton, wcost_append, wcost_cons, wcost_nil, mul_one]
    exact h1.trans (le_of_eq (by ring))

theorem isOn_zero (h0 : Bd 𝓕 [] F δ) : IsOn 𝓕 0 F δ := fun w hw => by
  rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]; exact h0

theorem IsO.of_pd (h0 : Bd 𝓕 [] F δ)
    (h : ∀ i, IsO 𝓕 (fun C => SF.pd i (F C)) (fun C p => 𝓕.cost C i * δ C p)) : IsO 𝓕 F δ :=
  isO_iff_forall_isOn.2 fun m => match m with
    | 0 => isOn_zero h0
    | m + 1 => IsOn.succ h0 fun i => (h i).isOn m

/-! ### Algebraic operations -/

theorem Bd.add {w : List (Fin n)} (h : Bd 𝓕 w F δ) (h' : Bd 𝓕 w G δ) :
    Bd 𝓕 w (fun C => F C + G C) δ := by
  have h0 := h.nonneg
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨max N N' + 1, ?_⟩
  filter_upwards [hN, hN', h0] with C h1 h2 h3 p hp
  have hw := (wcost_pos (𝓕.cost_pos C) w).le
  have e1 : C.L ^ N ≤ C.L ^ max N N' := pow_le_pow_right₀ C.one_le_L (le_max_left _ _)
  have e2 : C.L ^ N' ≤ C.L ^ max N N' := pow_le_pow_right₀ C.one_le_L (le_max_right _ _)
  have hd := h3 p hp
  have hp0 : 0 ≤ wcost (𝓕.cost C) w * C.L ^ max N N' * δ C p := by
    have := (pow_pos C.L_pos (max N N')).le
    positivity
  rw [pdw_add, coe_add, Pi.add_apply]
  calc _ ≤ ‖pdw w (F C) p‖ + ‖pdw w (G C) p‖ := norm_add_le _ _
    _ ≤ wcost (𝓕.cost C) w * C.L ^ N * δ C p + wcost (𝓕.cost C) w * C.L ^ N' * δ C p :=
        add_le_add (h1 p hp) (h2 p hp)
    _ ≤ wcost (𝓕.cost C) w * C.L ^ max N N' * δ C p + wcost (𝓕.cost C) w * C.L ^ max N N' * δ C p := by
        gcongr
    _ = 2 * (wcost (𝓕.cost C) w * C.L ^ max N N' * δ C p) := by ring
    _ ≤ C.L * (wcost (𝓕.cost C) w * C.L ^ max N N' * δ C p) := mul_le_mul_of_nonneg_right C.hL hp0
    _ = _ := by rw [pow_succ]; ring

theorem Bd.neg {w : List (Fin n)} (h : Bd 𝓕 w F δ) : Bd 𝓕 w (fun C => -F C) δ := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C h1 p hp
  rw [pdw_neg, coe_neg, Pi.neg_apply, norm_neg]; exact h1 p hp

theorem IsOn.add (h : IsOn 𝓕 m F δ) (h' : IsOn 𝓕 m G δ) : IsOn 𝓕 m (fun C => F C + G C) δ :=
  fun w hw => (h w hw).add (h' w hw)

theorem IsO.add (h : IsO 𝓕 F δ) (h' : IsO 𝓕 G δ) : IsO 𝓕 (fun C => F C + G C) δ :=
  fun w => (h w).add (h' w)

theorem IsO.neg (h : IsO 𝓕 F δ) : IsO 𝓕 (fun C => -F C) δ := fun w => (h w).neg

theorem IsOn.neg (h : IsOn 𝓕 m F δ) : IsOn 𝓕 m (fun C => -F C) δ := fun w hw => (h w hw).neg

theorem IsO.sub (h : IsO 𝓕 F δ) (h' : IsO 𝓕 G δ) : IsO 𝓕 (fun C => F C - G C) δ :=
  (h.add h'.neg).congr' fun _ => (sub_eq_add_neg _ _).symm

theorem IsOn.sub (h : IsOn 𝓕 m F δ) (h' : IsOn 𝓕 m G δ) : IsOn 𝓕 m (fun C => F C - G C) δ :=
  (h.add h'.neg).congr' fun _ => (sub_eq_add_neg _ _).symm

theorem isO_zero (hδ : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ δ C p) :
    IsO 𝓕 (fun _ => (0 : SF (Pt n) 𝕜)) δ := fun w => ⟨0, by
  filter_upwards [hδ] with C hC p hp
  have := hC p hp
  have := (wcost_pos (𝓕.cost_pos C) w).le
  simp only [pdw_zero, coe_zero, Pi.zero_apply, norm_zero, pow_zero, mul_one]
  positivity⟩

theorem IsO.nonneg (h : IsO 𝓕 F δ) : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ δ C p := (h []).nonneg

theorem IsO.sum {ι : Type*} {s : Finset ι} {F : ι → Fam k n 𝕜}
    (hδ : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ δ C p) (h : ∀ i ∈ s, IsO 𝓕 (F i) δ) :
    IsO 𝓕 (fun C => ∑ i ∈ s, F i C) δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isO_zero hδ
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr' fun C => ?_
    rw [Finset.sum_insert hi]

theorem Bd.mul_nil (h : Bd 𝓕 [] F δ) (h' : Bd 𝓕 [] G δ') :
    Bd 𝓕 [] (fun C => F C * G C) (fun C p => δ C p * δ' C p) := by
  have h0 := h.nonneg
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨N + N', ?_⟩
  filter_upwards [hN, hN', h0] with C h1 h2 h3 p hp
  have a1 := h1 p hp
  have a2 := h2 p hp
  have a3 := h3 p hp
  simp only [pdw_nil, wcost_nil, one_mul] at a1 a2 ⊢
  rw [coe_mul, Pi.mul_apply, norm_mul, pow_add]
  have := (pow_pos C.L_pos N).le
  calc _ ≤ C.L ^ N * δ C p * (C.L ^ N' * δ' C p) := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Leibniz' rule: `O(δ) O(δ') ⊆ O(δδ')`. -/
theorem IsOn.mul (h : IsOn 𝓕 m F δ) (h' : IsOn 𝓕 m G δ') :
    IsOn 𝓕 m (fun C => F C * G C) (fun C p => δ C p * δ' C p) := by
  induction m generalizing F G δ δ' with
  | zero => exact isOn_zero ((h [] le_rfl).mul_nil (h' [] le_rfl))
  | succ m ih =>
    refine IsOn.succ ((h [] (by simp)).mul_nil (h' [] (by simp))) fun i => ?_
    have a1 := ih (h.of_le (Nat.le_succ m)) (h'.pd i)
    have a2 := ih (h'.of_le (Nat.le_succ m)) (h.pd i)
    refine ((a1.mono (.of_le ?_)).add (a2.mono (.of_le ?_))).congr' fun C => (pd_mul i _ _).symm
    · exact Eventually.of_forall fun C p _ => le_of_eq (by ring)
    · exact Eventually.of_forall fun C p _ => le_of_eq (by ring)

theorem IsO.mul (h : IsO 𝓕 F δ) (h' : IsO 𝓕 G δ') :
    IsO 𝓕 (fun C => F C * G C) (fun C p => δ C p * δ' C p) :=
  isO_iff_forall_isOn.2 fun m => (h.isOn m).mul (h'.isOn m)

/-- Constants. -/
theorem isO_const {c : Config k → 𝕜} (h : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ‖c C‖ ≤ C.L ^ N * δ C p) :
    IsO 𝓕 (fun C => const (c C)) δ := by
  intro w
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  rcases eq_or_ne w [] with rfl | hw
  · simpa using hC p hp
  · rw [pdw_const w hw]
    have h1 := (norm_nonneg _).trans (hC p hp)
    have h2 := (wcost_pos (𝓕.cost_pos C) w).le
    simp only [coe_zero, Pi.zero_apply, norm_zero]
    rw [mul_assoc]; positivity

theorem IsO.const_mul {c : Config k → 𝕜} {a : Config k → ℝ}
    (hc : ∃ N : ℕ, ∀ᶠ C in ev k, ‖c C‖ ≤ C.L ^ N * a C) (h : IsO 𝓕 F δ) :
    IsO 𝓕 (fun C => const (c C) * F C) (fun C p => a C * δ C p) := by
  obtain ⟨N, hN⟩ := hc
  exact (isO_const (δ := fun C _ => a C) ⟨N, by filter_upwards [hN] with C hC p _ using hC⟩).mul h

theorem IsO.smul {c : Config k → 𝕜} {a : Config k → ℝ}
    (hc : ∃ N : ℕ, ∀ᶠ C in ev k, ‖c C‖ ≤ C.L ^ N * a C) (h : IsO 𝓕 F δ) :
    IsO 𝓕 (fun C => c C • F C) (fun C p => a C * δ C p) := h.const_mul hc

/-! ### Real functions, conjugation -/

theorem isO_ofReal {F : Fam k n ℝ} : IsO 𝓕 (fun C => (ofReal (F C) : SF (Pt n) 𝕜)) δ ↔ IsO 𝓕 F δ := by
  refine forall_congr' fun w => exists_congr fun N => eventually_congr (Eventually.of_forall fun C =>
    forall₂_congr fun p _ => ?_)
  rw [pdw_ofReal, ofReal_apply, RCLike.norm_ofReal, Real.norm_eq_abs]

theorem IsO.ofReal {F : Fam k n ℝ} (h : IsO 𝓕 F δ) : IsO 𝓕 (fun C => (ofReal (F C) : SF (Pt n) 𝕜)) δ :=
  isO_ofReal.2 h

theorem IsO.conj (h : IsO 𝓕 F δ) : IsO 𝓕 (fun C => SF.conj (F C)) δ := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  rw [pdw_conj, conj_apply, RCLike.norm_conj]; exact hC p hp

/-! ### Inverses and functions defined by differential equations -/

/-- If `F = O(1)`, `F G = 1` and `|G| ≤ L^N`, then `G = O(1)`. -/
theorem IsO.inv (h : IsO 𝓕 F (fun _ _ => 1)) (hG : ∀ C, F C * G C = 1)
    (h0 : Bd 𝓕 [] G (fun _ _ => 1)) : IsO 𝓕 G (fun _ _ => 1) := by
  refine isO_iff_forall_isOn.2 fun m => ?_
  induction m with
  | zero => exact isOn_zero h0
  | succ m ih =>
    refine IsOn.succ h0 fun i => ?_
    have h1 : ∀ C, SF.pd i (G C) = -(G C * G C * SF.pd i (F C)) := by
      intro C
      have h2 := congrArg (SF.pd i) (hG C)
      rw [pd_mul, pd_one] at h2
      have h3 := hG C
      linear_combination G C * h2 - SF.pd i (G C) * h3
    have h2 := ((ih.mul ih).mul ((h.pd i).isOn m)).neg
    refine (h2.mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by ring)))).congr'
      fun C => (h1 C).symm

/-- The value bound contained in the class. -/
theorem IsO.bound (h : IsO 𝓕 F δ) : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ‖F C p‖ ≤ C.L ^ N * δ C p := by
  obtain ⟨N, hN⟩ := h []
  exact ⟨N, by filter_upwards [hN] with C hC p hp; simpa using hC p hp⟩

theorem bd_nil_iff : Bd 𝓕 [] F δ ↔
    ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ‖F C p‖ ≤ C.L ^ N * δ C p := by
  simp [Bd]

end MHD
