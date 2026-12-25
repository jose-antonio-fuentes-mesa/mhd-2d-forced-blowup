/-
Two operations on profiles: the periodic extension in `θ` of a function supported in a small interval,
and the function frozen at a fixed time.
-/
import Mhd.Stage1.Propagation

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Supports in `θ` -/

/-- The support of `F(t, z, θ)` in `θ` is contained in `|θ| ≤ R`. -/
def SupT (R : ℝ) (F : SF (Pt 4) 𝕜) : Prop := ∀ t x y θ : ℝ, R < |θ| → F ![t, x, y, θ] = 0

namespace SupT

variable {R R' : ℝ} {F G : SF (Pt 4) 𝕜}

theorem pd (h : SupT R F) (i : Fin 4) : SupT R (pd i F) := by
  intro t x y θ hθ
  have ho : IsOpen {p : Pt 4 | R < |p 3|} := isOpen_lt continuous_const (continuous_apply 3).abs
  have h1 : ⇑F =ᶠ[𝓝 ![t, x, y, θ]] ⇑(0 : SF (Pt 4) 𝕜) := by
    filter_upwards [ho.mem_nhds hθ] with p hp
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    exact h t x y θ hp
  have h2 := (D_congr_of_eventuallyEq h1 (Pi.single i 1)).eq_of_nhds
  rw [pd_eq, h2, map_zero]; rfl

theorem mono (h : SupT R F) (hR : R ≤ R') : SupT R' F := fun t x y θ hθ => h t x y θ (hR.trans_lt hθ)
theorem zero : SupT R (0 : SF (Pt 4) 𝕜) := fun _ _ _ _ _ => rfl
theorem add (h : SupT R F) (h' : SupT R G) : SupT R (F + G) :=
  fun t x y θ hθ => by rw [coe_add, Pi.add_apply, h t x y θ hθ, h' t x y θ hθ, add_zero]
theorem neg (h : SupT R F) : SupT R (-F) :=
  fun t x y θ hθ => by rw [coe_neg, Pi.neg_apply, h t x y θ hθ, neg_zero]
theorem sub (h : SupT R F) (h' : SupT R G) : SupT R (F - G) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem mul_left (h : SupT R F) (G : SF (Pt 4) 𝕜) : SupT R (G * F) :=
  fun t x y θ hθ => by rw [coe_mul, Pi.mul_apply, h t x y θ hθ, mul_zero]
theorem mul_right (h : SupT R F) (G : SF (Pt 4) 𝕜) : SupT R (F * G) :=
  fun t x y θ hθ => by rw [coe_mul, Pi.mul_apply, h t x y θ hθ, zero_mul]
theorem pdw (h : SupT R F) (w : List (Fin 4)) : SupT R (pdw w F) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.pd i

end SupT

/-! ### The periodic extension -/

/-- The representative of `θ` modulo `P` in `[-P/2, P/2)`. -/
def redT (P θ : ℝ) : ℝ := θ - P * round (θ / P)

theorem abs_redT_le {P : ℝ} (hP : 0 < P) (θ : ℝ) : |redT P θ| ≤ P / 2 := by
  have h := abs_sub_round (θ / P)
  have e : redT P θ = P * (θ / P - round (θ / P)) := by rw [redT]; field_simp
  rw [e, abs_mul, abs_of_pos hP]
  calc P * |θ / P - round (θ / P)| ≤ P * (1 / 2) := by gcongr
    _ = P / 2 := by ring

theorem abs_redT_le_abs {P : ℝ} (hP : 0 < P) (θ : ℝ) (n : ℤ) : |redT P θ| ≤ |θ - P * n| := by
  have h := round_le (θ / P) n
  have e : ∀ m : ℤ, θ - P * m = P * (θ / P - m) := fun m => by field_simp
  rw [redT, e, e, abs_mul, abs_mul]
  gcongr

/-- If the support of `F` is small, at most one term of the periodic extension is not zero. -/
theorem redT_eq_of_local {P R : ℝ} (hP : 0 < P) {F : SF (Pt 4) 𝕜} (hF : SupT R F) {θ₀ θ : ℝ}
    (hθ : |θ - θ₀| < P / 2 - R) (t x y : ℝ) :
    F ![t, x, y, redT P θ] = F ![t, x, y, θ - P * round (θ₀ / P)] := by
  rcases eq_or_ne (round (θ / P)) (round (θ₀ / P)) with h | h
  · rw [redT, h]
  · have h0 := abs_redT_le hP θ₀
    have h1 : |θ - P * round (θ₀ / P)| < P - R := by
      have : θ - P * round (θ₀ / P) = (θ - θ₀) + redT P θ₀ := by rw [redT]; ring
      rw [this]
      linarith [abs_add_le (θ - θ₀) (redT P θ₀)]
    have h2 : P ≤ |redT P θ| + |θ - P * round (θ₀ / P)| := by
      have h3 : P * ((round (θ₀ / P) : ℝ) - round (θ / P)) = redT P θ - (θ - P * round (θ₀ / P)) := by
        rw [redT]; ring
      have h4 : (1 : ℝ) ≤ |((round (θ₀ / P) : ℝ) - round (θ / P))| := by
        have : (round (θ₀ / P) - round (θ / P)) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
        exact_mod_cast Int.one_le_abs this
      calc P = P * 1 := (mul_one P).symm
        _ ≤ P * |((round (θ₀ / P) : ℝ) - round (θ / P))| := by gcongr
        _ = |redT P θ - (θ - P * round (θ₀ / P))| := by rw [← h3, abs_mul, abs_of_pos hP]
        _ ≤ _ := abs_sub _ _
    have h5 := abs_redT_le_abs hP θ (round (θ₀ / P))
    rw [hF _ _ _ _ (by linarith), hF _ _ _ _ (by linarith)]

/-- The condition under which the periodic extension is smooth. -/
def PerOK (P : ℝ) (F : SF (Pt 4) 𝕜) : Prop := 0 < P ∧ ∃ R < P / 2, SupT R F

theorem perF_local {P : ℝ} {F : SF (Pt 4) 𝕜} (h : PerOK P F) (p : Pt 4) :
    (fun q : Pt 4 => F ![q 0, q 1, q 2, redT P (q 3)]) =ᶠ[𝓝 p]
      ⇑(shT (const (-(P * round (p 3 / P)))) F) := by
  obtain ⟨hP, R, hR, hF⟩ := h
  have ho : IsOpen {q : Pt 4 | |q 3 - p 3| < P / 2 - R} :=
    isOpen_lt ((continuous_apply 3).sub continuous_const).abs continuous_const
  filter_upwards [ho.mem_nhds (show |p 3 - p 3| < P / 2 - R by simpa using hR)] with q hq
  rw [redT_eq_of_local hP hF hq, shT_apply, const_apply, sub_eq_add_neg]

open Classical in
/-- **The periodic extension** `θ ↦ ∑ₙ F(θ - nP)` of a function supported in `|θ| ≤ R < P/2`. -/
def per (P : ℝ) (F : SF (Pt 4) 𝕜) : SF (Pt 4) 𝕜 :=
  if h : PerOK P F then ⟨fun q => F ![q 0, q 1, q 2, redT P (q 3)],
    contDiff_iff_contDiffAt.2 fun p => (SF.contDiff _).contDiffAt.congr_of_eventuallyEq (perF_local h p)⟩
  else 0

variable {P : ℝ} {F G : SF (Pt 4) 𝕜}

theorem per_apply (h : PerOK P F) (p : Pt 4) : per P F p = F ![p 0, p 1, p 2, redT P (p 3)] := by
  rw [per, dite_eq_left h]; rfl

theorem per_vec (h : PerOK P F) (t x y θ : ℝ) : per P F ![t, x, y, θ] = F ![t, x, y, redT P θ] :=
  per_apply h _

theorem per_local (h : PerOK P F) (p : Pt 4) :
    ⇑(per P F) =ᶠ[𝓝 p] ⇑(shT (const (-(P * round (p 3 / P)))) F) := by
  filter_upwards [perF_local h p] with q hq
  rw [per_apply h, hq]

theorem PerOK.pd (h : PerOK P F) (i : Fin 4) : PerOK P (pd i F) :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.pd i⟩
theorem PerOK.pdw (h : PerOK P F) (w : List (Fin 4)) : PerOK P (pdw w F) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.pd i
theorem PerOK.add (h : PerOK P F) (h' : PerOK P G) : PerOK P (F + G) := by
  obtain ⟨hP, R, hR, hF⟩ := h
  obtain ⟨_, R', hR', hG⟩ := h'
  exact ⟨hP, max R R', max_lt hR hR', (hF.mono (le_max_left _ _)).add (hG.mono (le_max_right _ _))⟩
theorem PerOK.mul_left (h : PerOK P F) (G : SF (Pt 4) 𝕜) : PerOK P (G * F) :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.mul_left G⟩

theorem pd_per (h : PerOK P F) (i : Fin 4) : pd i (per P F) = per P (pd i F) := by
  ext p
  have h1 := (D_congr_of_eventuallyEq (per_local h p) (Pi.single i 1)).eq_of_nhds
  have h2 := (per_local (h.pd i) p).eq_of_nhds
  rw [h2, pd_eq, h1, ← pd_eq]
  by_cases hi : i = 0
  · subst hi
    rw [pd0_shT, d1, D_const, map_zero, map_zero, zero_mul, add_zero]
  · rw [pd_shT_ne _ _ hi]

theorem pdw_per (h : PerOK P F) (w : List (Fin 4)) : pdw w (per P F) = per P (pdw w F) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, pd_per (h.pdw w), pdw_cons]

theorem redT_add {P : ℝ} (hP : 0 < P) (θ : ℝ) (n : ℤ) : redT P (θ + P * n) = redT P θ := by
  rw [redT, redT]
  have : (θ + P * n) / P = θ / P + n := by field_simp
  rw [this, round_add_intCast]
  push_cast; ring

theorem perT_per (h : PerOK P F) : PerT P (per P F) := by
  rw [perT_iff']
  intro t x y θ
  have := redT_add h.1 θ 1
  rw [Int.cast_one, mul_one] at this
  rw [per_vec h, per_vec h, this]

/-- In the interval `|θ| < P/2` the extension coincides with the function. -/
theorem redT_eq_self {P θ : ℝ} (hP : 0 < P) (h : |θ| < P / 2) : redT P θ = θ := by
  have : round (θ / P) = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h
    constructor
    · rw [le_div_iff₀ hP]; linarith
    · rw [div_lt_iff₀ hP]; linarith
  rw [redT, this]; simp

theorem per_eq (h : PerOK P F) {t x y θ : ℝ} (hθ : |θ| < P / 2) :
    per P F ![t, x, y, θ] = F ![t, x, y, θ] := by rw [per_vec h, redT_eq_self h.1 hθ]

/-- The extension vanishes away from the translates of the support. -/
theorem per_eq_zero (h : PerOK P F) {R : ℝ} (hF : SupT R F) {t x y θ : ℝ}
    (hθ : ∀ n : ℤ, R < |θ - P * n|) : per P F ![t, x, y, θ] = 0 := by
  rw [per_vec h]; exact hF _ _ _ _ (hθ _)

theorem per_translate (h : PerOK P F) (t x y θ : ℝ) (n : ℤ) :
    per P F ![t, x, y, θ + P * n] = per P F ![t, x, y, θ] := by
  rw [per_vec h, per_vec h, redT_add h.1]

/-! ### Freezing the time -/

/-- `F(t₀, z, θ)`. -/
def frz (t₀ : ℝ) : SF (Pt 4) 𝕜 →+* SF (Pt 4) 𝕜 := subst ![const t₀, X 1, X 2, X 3]

theorem frz_vec (t₀ : ℝ) (F : SF (Pt 4) 𝕜) (t x y θ : ℝ) : frz t₀ F ![t, x, y, θ] = F ![t₀, x, y, θ] := by
  rw [frz, subst_apply]
  congr 1
  ext i; fin_cases i <;> rfl

theorem pd0_frz (t₀ : ℝ) (F : SF (Pt 4) 𝕜) : pd 0 (frz t₀ F) = 0 := by
  rw [frz, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd 0 (const t₀)) + _ * ofReal (pd 0 (X 1)) + _ * ofReal (pd 0 (X 2)) +
    _ * ofReal (pd 0 (X 3)) = _
  simp [pd_X]

theorem pd_frz_ne (t₀ : ℝ) (F : SF (Pt 4) 𝕜) {i : Fin 4} (hi : i ≠ 0) :
    pd i (frz t₀ F) = frz t₀ (pd i F) := by
  rw [frz, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd i (const t₀)) + _ * ofReal (pd i (X 1)) + _ * ofReal (pd i (X 2)) +
    _ * ofReal (pd i (X 3)) = _
  fin_cases i
  · exact absurd rfl hi
  · simp [pd_X]
  · simp [pd_X]
  · simp [pd_X]

theorem pdw_frz (t₀ : ℝ) (F : SF (Pt 4) 𝕜) {w : List (Fin 4)} (hw : ∀ i ∈ w, i ≠ 0) :
    pdw w (frz t₀ F) = frz t₀ (pdw w F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [pdw_cons, ih fun j hj => hw j (List.mem_cons_of_mem _ hj), pd_frz_ne _ _ (hw i (by simp)),
      pdw_cons]

theorem pdw_frz_zero (t₀ : ℝ) (F : SF (Pt 4) 𝕜) {w : List (Fin 4)} (hw : ¬∀ i ∈ w, i ≠ 0) :
    pdw w (frz t₀ F) = 0 := by
  push Not at hw
  obtain ⟨i, hi, rfl⟩ := hw
  have hperm : w.Perm (w.erase 0 ++ [0]) :=
    (List.perm_cons_erase hi).trans (List.perm_append_singleton _ _).symm
  rw [pdw_perm hperm, pdw_append, pdw_singleton, pd0_frz, pdw_zero]

/-- Functions that coincide at a time have the same derivatives in `z, θ` at that time. -/
theorem pdw_eq_of_slice {F G : SF (Pt 4) 𝕜} {t₀ : ℝ}
    (h : ∀ x y θ : ℝ, F ![t₀, x, y, θ] = G ![t₀, x, y, θ]) {w : List (Fin 4)} (hw : ∀ i ∈ w, i ≠ 0)
    (x y θ : ℝ) : pdw w F ![t₀, x, y, θ] = pdw w G ![t₀, x, y, θ] := by
  have h1 : frz t₀ F = frz t₀ G := by
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [frz_vec, frz_vec, h]
  rw [← frz_vec t₀ (pdw w F) 0, ← frz_vec t₀ (pdw w G) 0, ← pdw_frz _ _ hw, ← pdw_frz _ _ hw, h1]

theorem SupZ.frz {R : ℝ} (h : SupZ R F) (t₀ : ℝ) : SupZ R (frz t₀ F) :=
  fun t x y θ hxy => by rw [frz_vec]; exact h _ _ _ _ hxy
theorem SupT.frz {R : ℝ} (h : SupT R F) (t₀ : ℝ) : SupT R (frz t₀ F) :=
  fun t x y θ hθ => by rw [frz_vec]; exact h _ _ _ _ hθ
theorem SupZ.per {R : ℝ} (h : SupZ R F) (P : ℝ) : SupZ R (per P F) := by
  classical
  intro t x y θ hxy
  by_cases hP : PerOK P F
  · rw [per_vec hP]; exact h _ _ _ _ hxy
  · rw [MHD.per, dite_eq_right hP]; rfl

/-! ### Classes -/

section Classes

variable {k : ℕ} {s s' : ℕ} {J J' : Config k → Set ℝ} {ς ς' : Weight k 4} {a : ℤ} {F : Fam k 4 𝕜}

/-- The periodic extension is `O(1)`. -/
theorem IsO.per (h : IsO (fr4 J s) F (Wt a ς)) (hp : ∀ᶠ C in ev k, PerOK C.P (F C))
    (hς : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ (fr4 J s).R C,
      ς C ![p 0, p 1, p 2, redT C.P (p 3)] ≤ C.L ^ N * ς' C p) :
    IsO (fr4 J s) (fun C => per C.P (F C)) (Wt a ς') := by
  intro w
  obtain ⟨N, hN⟩ := h w
  obtain ⟨N', hN'⟩ := hς
  refine ⟨N + N', ?_⟩
  filter_upwards [hN, hN', hp] with C h1 h2 h3 p hp
  rw [pdw_per h3, per_apply (h3.pdw w)]
  have hw := (wcost_pos ((fr4 J s).cost_pos C) w).le
  have hz := Λz_pos C a
  have hL := pow_pos C.L_pos N
  refine (h1 ![p 0, p 1, p 2, redT C.P (p 3)] hp).trans ?_
  calc _ ≤ wcost ((fr4 J s).cost C) w * C.L ^ N * (C.Λ ^ a * (C.L ^ N' * ς' C p)) := by
        rw [Wt]; gcongr; exact h2 p hp
    _ = _ := by rw [Wt, pow_add]; ring

theorem IsO.per' (h : IsO (fr4 J s) F (Wt a ς)) (hp : ∀ᶠ C in ev k, PerOK C.P (F C)) (hς : ThInd ς) :
    IsO (fr4 J s) (fun C => MHD.per C.P (F C)) (Wt a ς) :=
  h.per hp ⟨0, Eventually.of_forall fun C p _ => by
    rw [pow_zero, one_mul, ← hς C p (redT C.P (p 3)), update_three]⟩

/-- Translations by constants for weights that do not depend on `θ`. -/
theorem IsO.shc {c : Config k → ℝ} (h : IsO (fr4 J s) F (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J s) (fun C => shT (const (c C)) (F C)) (Wt a ς) := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C h1 p hp
  have e : pdw w (shT (const (c C)) (F C)) = shT (const (c C)) (pdw w (F C)) := by
    clear h1 hN hp
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [pdw_cons, ih, pdw_cons]
      by_cases hi : i = 0
      · subst hi; rw [pd0_shT, d1, D_const, map_zero, map_zero, zero_mul, add_zero]
      · rw [pd_shT_ne _ _ hi]
  rw [e, shT_apply]
  refine (h1 ![p 0, p 1, p 2, p 3 + c C] hp).trans (le_of_eq ?_)
  rw [Wt, Wt, ← hς C p (p 3 + c C), update_three]

/-- The function frozen at the time `t₀`. -/
theorem IsO.frz {t₀ : Config k → ℝ} (h : IsO (fr4 J s) F (Wt a ς)) (ht : ∀ᶠ C in ev k, t₀ C ∈ J C)
    (hς : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ (fr4 J' s').R C,
      ς C ![t₀ C, p 1, p 2, p 3] ≤ C.L ^ N * ς' C p)
    (h0 : ∀ᶠ C in ev k, ∀ p ∈ (fr4 J' s').R C, 0 ≤ ς' C p) :
    IsO (fr4 J' s') (fun C => MHD.frz (t₀ C) (F C)) (Wt a ς') := by
  intro w
  by_cases hw : ∀ i ∈ w, i ≠ 0
  · obtain ⟨N, hN⟩ := h w
    obtain ⟨N', hN'⟩ := hς
    refine ⟨N + N', ?_⟩
    filter_upwards [hN, hN', ht] with C h1 h2 h3 p hp
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    have hc : ∀ J s, wcost ((fr4 (k := k) J s).cost C) w = 1 := by
      intro J s
      clear h1 hN
      induction w with
      | nil => rfl
      | cons i w ih =>
        rw [wcost_cons, ih fun j hj => hw j (List.mem_cons_of_mem _ hj)]
        have := hw i (by simp)
        fin_cases i <;> first | exact absurd rfl this | exact one_mul _
    have hz := Λz_pos C a
    have hL := pow_pos C.L_pos N
    have h4 := h1 ![t₀ C, x, y, θ] ⟨h3, hp.2⟩
    rw [hc] at h4 ⊢
    rw [pdw_frz _ _ hw, frz_vec]
    refine h4.trans ?_
    calc _ ≤ 1 * C.L ^ N * (C.Λ ^ a * (C.L ^ N' * ς' C ![t, x, y, θ])) := by
          rw [Wt]; gcongr; exact h2 _ hp
      _ = _ := by rw [Wt, pow_add]; ring
  · refine ⟨0, ?_⟩
    filter_upwards [h0] with C h0 p hp
    rw [pdw_frz_zero _ _ hw]
    have h1 := (wcost_pos ((fr4 J' s').cost_pos C) w).le
    have h2 := mul_nonneg (Λz_pos C a).le (h0 p hp)
    simp only [coe_zero, Pi.zero_apply, norm_zero, pow_zero, mul_one]
    exact mul_nonneg h1 h2

end Classes

end MHD
