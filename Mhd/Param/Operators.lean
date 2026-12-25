/-
The classes `O(δ)` and the operators used in the construction: composition with functions of one
variable, convolutions in one variable, primitives, and functions that vanish on the plane `z = 0`.
-/
import Mhd.Param.Classes
import Mhd.Calc.Integral

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {𝓕 : Frame k n} {F G : Fam k n 𝕜} {δ δ' : Weight k n}

/-- Composition with functions of one variable. -/
theorem IsO.comp1 {g : Fam k n ℝ} {f : Config k → SF ℝ 𝕜}
    (hg : ∀ i, IsO 𝓕 (fun C => SF.pd i (g C)) (fun C _ => 𝓕.cost C i))
    (hf : ∀ j : ℕ, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C,
      ‖((fun h : SF ℝ 𝕜 => d1 h)^[j] (f C)) (g C p)‖ ≤ C.L ^ N * δ C p) :
    IsO 𝓕 (fun C => SF.comp1 (g C) (f C)) δ := by
  refine isO_iff_forall_isOn.2 fun m => ?_
  induction m generalizing f with
  | zero => exact isOn_zero (bd_nil_iff.2 (hf 0))
  | succ m ih =>
    refine IsOn.succ (bd_nil_iff.2 (hf 0)) fun i => ?_
    have h1 := ih (f := fun C => d1 (f C)) fun j => by
      simpa only [Function.iterate_succ_apply] using hf (j + 1)
    have h2 := h1.mul (((hg i).ofReal (𝕜 := 𝕜)).isOn m)
    refine (h2.mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (mul_comm _ _)))).congr'
      fun C => (D_comp1 (g C) (f C) _).symm

/-- Functions of one variable. -/
theorem pdw_lift (i : Fin n) (w : List (Fin n)) (f : SF ℝ 𝕜) :
    pdw w (lift i f) = if ∀ j ∈ w, j = i then lift i ((fun h : SF ℝ 𝕜 => d1 h)^[w.length] f) else 0 := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [pdw_cons, ih]
    by_cases h : ∀ j ∈ w, j = i
    · rw [ite_eq_left h]
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left (by simpa using h), pd_lift_self, List.length_cons, Function.iterate_succ_apply']
      · rw [ite_eq_right (by simp [hj]), pd_lift_ne (Ne.symm hj)]
    · rw [ite_eq_right h, map_zero, ite_eq_right]
      intro h'
      exact h fun j hj => h' j (List.mem_cons_of_mem _ hj)

theorem wcost_replicate (c : Fin n → ℝ) {i : Fin n} {w : List (Fin n)} (h : ∀ j ∈ w, j = i) :
    wcost c w = c i ^ w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [wcost_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj), h j (by simp), List.length_cons,
      pow_succ']

theorem isO_lift {i : Fin n} {f : Config k → SF ℝ 𝕜} (hδ : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ δ C p)
    (hf : ∀ j : ℕ, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C,
      ‖((fun h : SF ℝ 𝕜 => d1 h)^[j] (f C)) (p i)‖ ≤ 𝓕.cost C i ^ j * C.L ^ N * δ C p) :
    IsO 𝓕 (fun C => lift i (f C)) δ := by
  intro w
  by_cases h : ∀ j ∈ w, j = i
  · obtain ⟨N, hN⟩ := hf w.length
    refine ⟨N, ?_⟩
    filter_upwards [hN] with C hC p hp
    rw [pdw_lift, ite_eq_left h, lift_apply, wcost_replicate _ h]
    exact hC p hp
  · refine ⟨0, ?_⟩
    filter_upwards [hδ] with C hC p hp
    rw [pdw_lift, ite_eq_right h]
    have := hC p hp
    have := (wcost_pos (𝓕.cost_pos C) w).le
    simp only [coe_zero, Pi.zero_apply, norm_zero, pow_zero, mul_one]
    positivity

/-- Convolution with a kernel in one variable. -/
theorem IsO.kerOp {i : Fin n} {a b : Config k → ℝ} {K : Config k → SF ℝ 𝕜} (h : IsO 𝓕 F δ)
    (hR : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ∀ s : ℝ, p + s • Pi.single i (1 : ℝ) ∈ 𝓕.R C)
    (hδ' : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, 0 ≤ δ' C p)
    (hK : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ∀ s ∈ uIoc (a C) (b C),
      |b C - a C| * ‖K C s‖ * δ C (p + s • Pi.single i (1 : ℝ)) ≤ C.L ^ N * δ' C p) :
    IsO 𝓕 (fun C => SF.kerOp i (a C) (b C) (K C) (F C)) δ' := by
  intro w
  obtain ⟨N, hN⟩ := h w
  obtain ⟨N', hN'⟩ := hK
  refine ⟨N + N', ?_⟩
  filter_upwards [hN, hN', hR, hδ'] with C h1 h2 h3 h4 p hp
  have hw := (wcost_pos (𝓕.cost_pos C) w).le
  have hL := (pow_pos C.L_pos N).le
  rw [pdw_kerOp, kerOp_apply]
  rcases eq_or_ne (a C) (b C) with hab | hab
  · rw [hab, intervalIntegral.integral_same, norm_zero]
    have := h4 p hp
    have := (pow_pos C.L_pos (N + N')).le
    positivity
  · have hab' : 0 < |b C - a C| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hab))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := wcost (𝓕.cost C) w * C.L ^ N * (C.L ^ N' * δ' C p) / |b C - a C|) fun s hs => ?_).trans
        (le_of_eq ?_)
    · rw [le_div_iff₀ hab', norm_mul]
      have e1 := h1 _ (h3 p hp s)
      have e2 := h2 p hp s hs
      calc ‖K C s‖ * ‖pdw w (F C) (p + s • Pi.single i 1)‖ * |b C - a C|
          ≤ ‖K C s‖ * (wcost (𝓕.cost C) w * C.L ^ N * δ C (p + s • Pi.single i 1)) * |b C - a C| := by
            gcongr
        _ = wcost (𝓕.cost C) w * C.L ^ N * (|b C - a C| * ‖K C s‖ * δ C (p + s • Pi.single i 1)) := by
            ring
        _ ≤ _ := by gcongr
    · field_simp
      rw [pow_add]; ring

/-- The primitive in one variable, for general weights. -/
theorem IsO.prim {i : Fin n} {a : Config k → ℝ} (h : IsO 𝓕 F δ)
    (hR : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C, ∀ s ∈ uIoc (a C) (p i), Function.update p i s ∈ 𝓕.R C)
    (hint : ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C,
      IntervalIntegrable (fun s => δ C (Function.update p i s)) volume (a C) (p i))
    (h1 : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C,
      |∫ s in (a C)..(p i), δ C (Function.update p i s)| ≤ C.L ^ N * δ' C p)
    (h2 : WLe 𝓕 δ fun C p => 𝓕.cost C i * δ' C p) :
    IsO 𝓕 (fun C => SF.prim i (a C) (F C)) δ' := by
  classical
  have hcomm : ∀ (w : List (Fin n)), (∀ j ∈ w, j ≠ i) → ∀ (c : ℝ) (f : SF (Pt n) 𝕜),
      pdw w (SF.prim i c f) = SF.prim i c (pdw w f) := by
    intro w
    induction w with
    | nil => intro _ c f; rfl
    | cons j w ih =>
      intro hw c f
      rw [pdw_cons, ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)), pd_prim_ne (hw j (by simp)),
        pdw_cons]
  intro w
  by_cases hw : ∀ j ∈ w, j ≠ i
  · obtain ⟨N, hN⟩ := h w
    obtain ⟨N', hN'⟩ := h1
    refine ⟨N + N', ?_⟩
    filter_upwards [hN, hN', hR, hint] with C g1 g2 g3 g4 p hp
    have hwc := (wcost_pos (𝓕.cost_pos C) w).le
    have hL := (pow_pos C.L_pos N).le
    rw [hcomm w hw, prim_apply]
    have e1 : ‖∫ s in (a C)..(p i), pdw w (F C) (Function.update p i s)‖ ≤
        |∫ s in (a C)..(p i), wcost (𝓕.cost C) w * C.L ^ N * δ C (Function.update p i s)| := by
      refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ((g4 p hp).const_mul _)
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
      exact g1 _ (g3 p hp s hs)
    refine e1.trans ?_
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity), pow_add]
    calc _ ≤ wcost (𝓕.cost C) w * C.L ^ N * (C.L ^ N' * δ' C p) := by gcongr; exact g2 p hp
      _ = _ := by ring
  · push Not at hw
    obtain ⟨j, hj, rfl⟩ := hw
    -- the derivative in the variable `j` cancels the primitive
    set w' := w.erase j with hw'
    have hperm : w.Perm (w' ++ [j]) :=
      (List.perm_cons_erase hj).trans (List.perm_append_singleton _ _).symm
    obtain ⟨N, hN⟩ := h w'
    obtain ⟨N', hN'⟩ := h2
    refine ⟨N + N', ?_⟩
    filter_upwards [hN, hN'] with C g1 g2 p hp
    have hwc := (wcost_pos (𝓕.cost_pos C) w').le
    have hL := (pow_pos C.L_pos N).le
    have e2 : wcost (𝓕.cost C) w = wcost (𝓕.cost C) w' * 𝓕.cost C j := by
      have : wcost (𝓕.cost C) w = wcost (𝓕.cost C) (w' ++ [j]) := (hperm.map _).prod_eq
      rw [this, wcost_append, wcost_cons, wcost_nil, mul_one]
    rw [pdw_perm hperm, pdw_append, pdw_singleton, pd_prim_self, e2, pow_add]
    calc _ ≤ wcost (𝓕.cost C) w' * C.L ^ N * δ C p := g1 p hp
      _ ≤ wcost (𝓕.cost C) w' * C.L ^ N * (C.L ^ N' * (𝓕.cost C j * δ' C p)) := by
          gcongr; exact g2 p hp
      _ = _ := by ring

/-- **Functions that vanish on the plane `z = 0`** are controlled by their derivatives in `z`.  Here
`n = 4` and the variables number `1, 2` are `z₁, z₂`. -/
theorem IsO.of_vanish {𝓕 : Frame k 4} {F : Fam k 4 𝕜} {δ : Weight k 4}
    (hF : ∀ C, ∀ p : Pt 4, p 1 = 0 → p 2 = 0 → F C p = 0)
    (h1 : IsO 𝓕 (fun C => SF.pd 1 (F C)) δ) (h2 : IsO 𝓕 (fun C => SF.pd 2 (F C)) δ)
    (hc : ∀ C, 1 ≤ 𝓕.cost C 1 ∧ 1 ≤ 𝓕.cost C 2)
    (hR : ∀ C, ∀ p ∈ 𝓕.R C, |p 1| ≤ 4 ∧ |p 2| ≤ 4 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ![p 0, s * p 1, s * p 2, p 3] ∈ 𝓕.R C ∧ δ C ![p 0, s * p 1, s * p 2, p 3] ≤ δ C p) :
    IsO 𝓕 F δ := by
  classical
  have hz : ∀ C, ∀ w : List (Fin 4), (∀ j ∈ w, j = 0 ∨ j = 3) →
      ∀ p : Pt 4, p 1 = 0 → p 2 = 0 → pdw w (F C) p = 0 := by
    intro C w
    induction w with
    | nil => intro _ p h1 h2; exact hF C p h1 h2
    | cons j w ih =>
      intro hw p p1 p2
      have ih' := ih fun l hl => hw l (List.mem_cons_of_mem _ hl)
      rw [pdw_cons, pd_eq, D_apply]
      -- the function vanishes along the line in the direction `j`
      have hd := (pdw w (F C)).differentiableAt p
      have hl : HasDerivAt (fun s : ℝ => pdw w (F C) (p + s • Pi.single j (1 : ℝ)))
          (fderiv ℝ (⇑(pdw w (F C))) p (Pi.single j 1)) 0 := by
        have hline : HasDerivAt (fun s : ℝ => p + s • (Pi.single j (1 : ℝ) : Pt 4))
            (Pi.single j 1) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Pt 4)).const_add p
        have h3 : HasFDerivAt (⇑(pdw w (F C))) (fderiv ℝ (⇑(pdw w (F C))) p)
            (p + (0 : ℝ) • (Pi.single j (1 : ℝ) : Pt 4)) := by
          simpa using hd.hasFDerivAt
        exact h3.comp_hasDerivAt 0 hline
      have h0 : (fun s : ℝ => pdw w (F C) (p + s • Pi.single j (1 : ℝ))) = fun _ => 0 := by
        funext s
        refine ih' _ ?_ ?_
        · rcases hw j (by simp) with rfl | rfl <;> simp [p1]
        · rcases hw j (by simp) with rfl | rfl <;> simp [p2]
      rw [h0] at hl
      exact hl.unique (hasDerivAt_const _ _)
  intro w
  by_cases hw : ∀ j ∈ w, j = 0 ∨ j = 3
  · obtain ⟨N, hN⟩ := h1 w
    obtain ⟨N', hN'⟩ := h2 w
    refine ⟨max N N' + 3, ?_⟩
    filter_upwards [hN, hN', (h1 []).nonneg] with C g1 g2 g3 p hp
    obtain ⟨b1, b2, hs⟩ := hR C p hp
    have hδ := g3 p hp
    have hwc := (wcost_pos (𝓕.cost_pos C) w).le
    have e1 : C.L ^ N ≤ C.L ^ max N N' := pow_le_pow_right₀ C.one_le_L (le_max_left _ _)
    have e2 : C.L ^ N' ≤ C.L ^ max N N' := pow_le_pow_right₀ C.one_le_L (le_max_right _ _)
    have hL := (pow_pos C.L_pos (max N N')).le
    set B := wcost (𝓕.cost C) w * C.L ^ max N N' * δ C p with hB
    have hB0 : 0 ≤ B := by positivity
    -- the function on the segment
    set γ : ℝ → Pt 4 := fun s => ![p 0, s * p 1, s * p 2, p 3] with hγ
    have hγd : ∀ s, HasDerivAt γ ![0, p 1, p 2, 0] s := by
      intro s
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hasDerivAt_const s (p 0)
      · simpa [hγ] using (hasDerivAt_id' s).mul_const (p 1)
      · simpa [hγ] using (hasDerivAt_id' s).mul_const (p 2)
      · exact hasDerivAt_const s (p 3)
    have hd : ∀ s, HasDerivAt (fun s => pdw w (F C) (γ s))
        (fderiv ℝ (⇑(pdw w (F C))) (γ s) ![0, p 1, p 2, 0]) s := fun s =>
      ((pdw w (F C)).differentiableAt _).hasFDerivAt.comp_hasDerivAt s (hγd s)
    have hv : ∀ q : Pt 4, fderiv ℝ (⇑(pdw w (F C))) q ![0, p 1, p 2, 0] =
        ((p 1 : ℝ) : 𝕜) * pdw w (SF.pd 1 (F C)) q + ((p 2 : ℝ) : 𝕜) * pdw w (SF.pd 2 (F C)) q := by
      intro q
      rw [← D_apply, D_eq_sum, Fin.sum_univ_four, pdw_pd, pdw_pd]
      simp
    have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ (⇑(pdw w (F C))) (γ s) ![0, p 1, p 2, 0]‖ ≤ 8 * B := by
      intro s hs'
      obtain ⟨m1, m2⟩ := hs s ⟨hs'.1, hs'.2.le⟩
      have k1 : ‖pdw w (SF.pd 1 (F C)) (γ s)‖ ≤ B := (g1 _ m1).trans (by
        have := g3 _ m1
        rw [hB]; gcongr)
      have k2 : ‖pdw w (SF.pd 2 (F C)) (γ s)‖ ≤ B := (g2 _ m1).trans (by
        have := g3 _ m1
        rw [hB]; gcongr)
      rw [hv]
      calc _ ≤ ‖((p 1 : ℝ) : 𝕜) * pdw w (SF.pd 1 (F C)) (γ s)‖ +
            ‖((p 2 : ℝ) : 𝕜) * pdw w (SF.pd 2 (F C)) (γ s)‖ := norm_add_le _ _
        _ ≤ 4 * B + 4 * B := by
            rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
            gcongr
        _ = 8 * B := by ring
    have h4 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => pdw w (F C) (γ s))
      (f' := fun s => fderiv ℝ (⇑(pdw w (F C))) (γ s) ![0, p 1, p 2, 0]) (a := 0) (b := 1) (C := 8 * B)
      (fun s _ => (hd s).hasDerivWithinAt) hbound 1 ⟨zero_le_one, le_rfl⟩
    have h5 : pdw w (F C) (γ 0) = 0 := hz C w hw _ (by simp [hγ]) (by simp [hγ])
    have h6 : γ 1 = p := by ext i; fin_cases i <;> simp [hγ]
    rw [h5, sub_zero, h6, sub_zero, mul_one] at h4
    refine h4.trans ?_
    have h8 : (8 : ℝ) ≤ C.L ^ 3 := by
      have := C.hL
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ C.L ^ 3 := by gcongr
    calc 8 * B ≤ C.L ^ 3 * B := by gcongr
      _ = _ := by rw [hB, pow_add]; ring
  · push Not at hw
    obtain ⟨j, hj, hj0, hj3⟩ := hw
    have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    set w' := w.erase j with hw'
    have hperm : w.Perm (w' ++ [j]) :=
      (List.perm_cons_erase hj).trans (List.perm_append_singleton _ _).symm
    have hN : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ p ∈ 𝓕.R C,
        ‖pdw w' (SF.pd j (F C)) p‖ ≤ wcost (𝓕.cost C) w' * C.L ^ N * δ C p := by
      rcases hj' with rfl | rfl
      · exact h1 w'
      · exact h2 w'
    obtain ⟨N, hN⟩ := hN
    refine ⟨N, ?_⟩
    filter_upwards [hN, (h1 []).nonneg] with C g1 g3 p hp
    have hδ := g3 p hp
    have hwc := (wcost_pos (𝓕.cost_pos C) w').le
    have hL := (pow_pos C.L_pos N).le
    have hcj : 1 ≤ 𝓕.cost C j := by
      rcases hj' with rfl | rfl
      · exact (hc C).1
      · exact (hc C).2
    have e2 : wcost (𝓕.cost C) w = wcost (𝓕.cost C) w' * 𝓕.cost C j := by
      have : wcost (𝓕.cost C) w = wcost (𝓕.cost C) (w' ++ [j]) := (hperm.map _).prod_eq
      rw [this, wcost_append, wcost_cons, wcost_nil, mul_one]
    rw [pdw_perm hperm, pdw_append, pdw_singleton, e2]
    refine (g1 p hp).trans ?_
    calc wcost (𝓕.cost C) w' * C.L ^ N * δ C p
        ≤ wcost (𝓕.cost C) w' * C.L ^ N * δ C p * 𝓕.cost C j :=
          le_mul_of_one_le_right (by positivity) hcj
      _ = _ := by ring

end MHD
