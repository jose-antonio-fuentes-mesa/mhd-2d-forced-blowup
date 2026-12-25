/-
Section 9.1 of the paper: the classes of functions of `(t, x)`, and the size of a pull-back.
-/
import Mhd.Final.Eval

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The region `{t ∈ J, |z₁|, |z₂| < 4}` in the variables `(t, x)`; all the derivatives cost `Λ^c`. -/
def fr3 (J : Config k → Set ℝ) (c : ℕ) : Frame k 3 where
  R C := {p | p 0 ∈ J C ∧ |C.gz 0 p| < 4 ∧ |C.gz 1 p| < 4}
  cost C _ := C.Λ ^ c
  cost_pos C _ := pow_pos C.Λ_pos c

section Classes

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {𝓕 : Frame k n} {F G : Fam k n 𝕜} {a b d : ℤ} {m : ℕ}

theorem IsOn.up' (h : IsOn 𝓕 m F (Wt a one1)) (hab : a ≤ b) : IsOn 𝓕 m F (Wt b one1) :=
  h.mono (.of_le (Eventually.of_forall fun C p _ => by rw [Wt_one, Wt_one]; exact Λz_le C hab))

theorem IsOn.coef (h : IsO 𝓕 G (Wt a one1)) (h' : IsOn 𝓕 m F (Wt b one1)) (hd : a + b ≤ d) :
    IsOn 𝓕 m (fun C => F C * G C) (Wt d one1) :=
  ((h'.mul (h.isOn m)).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
    rw [Wt_one, Wt_one, Wt_one, ← Λz_add, add_comm b a])))).up' hd

theorem isOn_zero' : IsOn 𝓕 m (fun _ => (0 : SF (Pt n) 𝕜)) (Wt a one1) :=
  (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)).isOn m

theorem IsOn.sum4 {F : Fin 4 → Fam k n 𝕜} (h : ∀ l, IsOn 𝓕 m (F l) (Wt a one1)) :
    IsOn 𝓕 m (fun C => ∑ l, F l C) (Wt a one1) :=
  ((((h 0).add (h 1)).add (h 2)).add (h 3)).congr' fun C => by rw [Fin.sum_univ_four]

end Classes

section Frame3

variable {𝕜 : Type*} [RCLike 𝕜] {J : Config k → Set ℝ} {c c' : ℕ} {a : ℤ}

theorem fr3_cost (C : Config k) (i : Fin 3) : (fr3 J c).cost C i = C.Λ ^ c := rfl

theorem IsO.mono3 {F : Fam k 3 𝕜} {ς : Weight k 3} (h : IsO (fr3 J c) F ς) (hc : c ≤ c') : IsO (fr3 J c') F ς :=
  h.mono_frame (Eventually.of_forall fun _ => Subset.rfl)
    (Eventually.of_forall fun C _ => pow_le_pow_right₀ C.one_le_Λ hc)

theorem IsO.pd3 {F : Fam k 3 𝕜} (h : IsO (fr3 J c) F (Wt a one1)) (i : Fin 3) :
    IsO (fr3 J c) (fun C => SF.pd i (F C)) (Wt (a + c) one1) :=
  (h.pd i).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
    rw [Wt_one, Wt_one, fr3_cost, Λz_add, zpow_natCast]; ring)))

/-- To verify that a function is in a class it is enough to know its size and its first derivatives. -/
theorem IsOn.succ3 {F : Fam k 3 𝕜} {m : ℕ} (h0 : Bd (fr3 J c) [] F (Wt a one1))
    (h : ∀ i, IsOn (fr3 J c) m (fun C => SF.pd i (F C)) (Wt (a + c) one1)) :
    IsOn (fr3 J c) (m + 1) F (Wt a one1) :=
  IsOn.succ h0 fun i => (h i).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq (by
    rw [Wt_one, Wt_one, fr3_cost, Λz_add, zpow_natCast]; ring)))

theorem IsO.of_pd3 {F : Fam k 3 𝕜} (h0 : Bd (fr3 J c) [] F (Wt a one1))
    (h : ∀ i, IsO (fr3 J c) (fun C => SF.pd i (F C)) (Wt (a + c) one1)) : IsO (fr3 J c) F (Wt a one1) :=
  isO_iff_forall_isOn.2 fun m => match m with
    | 0 => isOn_zero h0
    | m + 1 => IsOn.succ3 h0 fun i => (h i).isOn m

/-- Functions of time. -/
theorem isO_time3 {f : Config k → SF ℝ 𝕜} (hf : ∀ l : ℕ, ∃ N : ℕ, ∀ᶠ C in ev k, ∀ t ∈ J C,
    ‖itd l (f C) t‖ ≤ C.Λ ^ (c * l) * C.L ^ N * C.Λ ^ a) :
    IsO (fr3 J c) (fun C => (lift 0 (f C) : SF3 𝕜)) (Wt a one1) := by
  refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C a).le) fun l => ?_
  obtain ⟨N, hN⟩ := hf l
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  rw [fr3_cost, Wt_one, ← pow_mul]; exact hC _ hp.1

/-- Functions of time which are `O(1)` as profiles. -/
theorem isO_time_of4 {f : Config k → SF ℝ 𝕜} (h : IsO (fr4 J 0) (fun C => (lift 0 (f C) : SF (Pt 4) 𝕜)) (Wt a one1)) :
    IsO (fr3 J c) (fun C => (lift 0 (f C) : SF3 𝕜)) (Wt a one1) := by
  refine isO_time3 fun l => ?_
  obtain ⟨N, hN⟩ := h (List.replicate l 0)
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC t ht
  have hr : ∀ j ∈ List.replicate l (0 : Fin 4), j = 0 := fun j hj => List.eq_of_mem_replicate hj
  have h1 := hC ![t, 0, 0, 0] ⟨ht, by change |(0 : ℝ)| < 4; norm_num, by change |(0 : ℝ)| < 4; norm_num⟩
  rw [pdw_lift, ite_eq_left hr, lift_apply, wcost_replicate _ hr, List.length_replicate, Wt_one] at h1
  have e : (fr4 J 0).cost C 0 = 1 := by change C.Λ ^ 0 = 1; exact pow_zero _
  rw [e, one_pow, one_mul] at h1
  refine h1.trans ?_
  have h2 : 1 ≤ C.Λ ^ (c * l) := one_le_pow₀ C.one_le_Λ
  have h3 := pow_pos C.L_pos N
  have h4 := Λz_pos C a
  calc C.L ^ N * C.Λ ^ a = 1 * C.L ^ N * C.Λ ^ a := by ring
    _ ≤ _ := by gcongr

end Frame3

/-! ### The change of variables -/

/-- The chain rule. -/
theorem Config.pd_sh (C : Config k) (F : Prof) (i : Fin 3) :
    pd i (C.sh F) = ∑ l, C.sh (pd l F) * ofReal (pd i (C.gsh l)) := pd_subst _ _ _

section Change

variable {J : Config k → Set ℝ} {c s : ℕ} {a : ℤ} (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia)
include hJ

theorem isO_pT (i j : Fin 2) : IsO (fr3 J c) (fun C => (lift 0 (C.psiiT i j) : SF3 ℝ)) (Wt 0 one1) :=
  isO_time_of4 (((isO_psii (s := 0) i j).mono_J hJ le_rfl).congr' fun C => (C.lift_psiiT i j).symm)

theorem isO_dpT (i j : Fin 2) : IsO (fr3 J c) (fun C => (lift 0 (d1 (C.psiiT i j)) : SF3 ℝ)) (Wt 0 one1) :=
  isO_time_of4 (((isO_pd0_psii (s := 0) i j).mono_J hJ le_rfl).congr' fun C => by
    rw [← C.lift_psiiT i j, pd_lift_self])

omit hJ in
theorem isO_const3 {𝕜 : Type*} [RCLike 𝕜] {x : Config k → 𝕜} (h : ∃ N : ℕ, ∀ᶠ C in ev k, ‖x C‖ ≤ C.L ^ N * C.Λ ^ a) :
    IsO (fr3 J c) (fun C => (const (x C) : SF3 𝕜)) (Wt a one1) := isO_const_wt h

omit hJ in
theorem isO_Λ3 : IsO (fr3 J c) (fun C => (const C.Λ : SF3 ℝ)) (Wt 1 one1) :=
  isO_const_wt ⟨0, Eventually.of_forall fun C => by
    rw [pow_zero, one_mul, zpow_one, Real.norm_of_nonneg C.Λ_pos.le]⟩

omit hJ in
/-- The variables `x₁, x₂` are `O(Λ⁻¹)` in the support of the layer. -/
theorem isO_x3 (hc : 1 ≤ c) (i : Fin 2) : IsO (fr3 J c) (fun _ => (X (xi i) : SF3 ℝ)) (Wt (-1) one1) := by
  refine IsO.of_pd3 (bd_nil_iff.2 ⟨2, ?_⟩) fun j => ?_
  · filter_upwards [ev_const_le_L (k := k) 8] with C hL p hp
    have h := congrArg (fun F : SF3 ℝ => F p) (C.shr_xx i)
    have hΛ := C.Λ_pos
    have hL0 := C.L_pos
    change C.Λ⁻¹ * (C.Ψ i 0 (p 0) * C.gz 0 p + C.Ψ i 1 (p 0) * C.gz 1 p) = X (xi i) p at h
    have b0 := C.lin.bound (p 0) i 0
    have b1 := C.lin.bound (p 0) i 1
    rw [← h, Wt_one, zpow_neg_one, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hΛ), mul_comm (C.L ^ 2)]
    have h1 : |C.Ψ i 0 (p 0) * C.gz 0 p + C.Ψ i 1 (p 0) * C.gz 1 p| ≤ C.L * 4 + C.L * 4 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul b0 hp.2.1.le (abs_nonneg _) hL0.le
      · rw [abs_mul]; exact mul_le_mul b1 hp.2.2.le (abs_nonneg _) hL0.le
    have h2 := inv_pos.2 hΛ
    calc _ ≤ C.Λ⁻¹ * (C.L * 4 + C.L * 4) := by gcongr
      _ ≤ C.Λ⁻¹ * C.L ^ 2 := by gcongr; nlinarith
  · have h1 : IsO (fr3 J c) (fun _ : Config k => (pd j (X (xi i)) : SF3 ℝ)) (Wt 0 one1) := by
      by_cases h : xi i = j
      · refine isO_one.congr' fun _ => ?_
        rw [h, pd_X_self]
      · refine (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)).congr' fun _ => ?_
        rw [pd_X_ne h]
    exact h1.up (by omega)

/-- The derivatives of the slow variables. -/
theorem isO_pd_gz (hc : 1 ≤ c) (i : Fin 3) (l : Fin 2) :
    IsO (fr3 J c) (fun C => pd i (C.gz l)) (Wt c one1) := by
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  by_cases hi : i = 0
  · have h1 := (isO_dpT (c := c) hJ l 0).coef_mul (isO_x3 (J := J) hc 0) (d := -1) (by norm_num)
    have h2 := (isO_dpT (c := c) hJ l 1).coef_mul (isO_x3 (J := J) hc 1) (d := -1) (by norm_num)
    refine ((isO_Λ3 (J := J) (c := c)).coef_mul (h1.add h2) (d := c) (by linarith)).congr' fun C => ?_
    have : pd 0 (C.gz l) = const C.Λ * (lift 0 (d1 (C.psiiT l 0)) * X 1 + lift 0 (d1 (C.psiiT l 1)) * X 2) := by
      rw [Config.gz, pd_mul, pd_const, map_add, pd_mul, pd_mul, pd_lift_self, pd_lift_self,
        pd_X_ne (by decide), pd_X_ne (by decide)]
      ring
    rw [hi, this]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = xi j := by
      fin_cases i
      · exact absurd rfl hi
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    refine ((isO_Λ3 (J := J) (c := c)).coef_mul (isO_pT (c := c) hJ l j) (d := c) (by linarith)).congr' fun C => ?_
    rw [C.pd_gz]

omit hJ in
/-- The value of a pull-back. -/
theorem bd_sh {F : Fam k 4 ℂ} (h : IsO (fr4 J s) F (Wt a one1)) :
    Bd (fr3 J c) [] (fun C => C.sh (F C)) (Wt a one1) := by
  obtain ⟨N, hN⟩ := h.bound
  refine bd_nil_iff.2 ⟨N, ?_⟩
  filter_upwards [hN] with C hC p hp
  exact hC _ hp

/-- **The size of a pull-back**: if the function does not depend on `θ`, or if the derivatives cost at least
`λ`. -/
theorem isOn_sh_aux (hc : 1 ≤ c) (hs : s ≤ c)
    (h3 : qq k ≤ c → ∀ i, IsO (fr3 J c) (fun C => pd i (C.gsh 3)) (Wt c one1)) (m : ℕ) :
    ∀ (F : Fam k 4 ℂ) (a : ℤ), IsO (fr4 J s) F (Wt a one1) → ((∀ C, Slow (F C)) ∨ qq k ≤ c) →
      IsOn (fr3 J c) m (fun C => C.sh (F C)) (Wt a one1) := by
  induction m with
  | zero => exact fun F a h _ => isOn_zero (bd_sh h)
  | succ m ih =>
    intro F a h hθ
    have hs' : (s : ℤ) ≤ c := by exact_mod_cast hs
    refine IsOn.succ3 (bd_sh h) fun i => ?_
    have sl : ∀ l : Fin 4, (∀ C, Slow (pd l (F C))) ∨ qq k ≤ c := fun l =>
      hθ.imp (fun h' C => (h' C).pd l) id
    have t0 : IsOn (fr3 J c) m (fun C => C.sh (pd 0 (F C)) * ofReal (pd i (C.gsh 0))) (Wt (a + c) one1) := by
      have h1 : IsO (fr3 J c) (fun C : Config k => (ofReal (pd i (C.gsh 0)) : SF3 ℂ)) (Wt 0 one1) := by
        have e : ∀ C : Config k, C.gsh 0 = X 0 := fun _ => rfl
        by_cases hi : (0 : Fin 3) = i
        · refine isO_one.congr' fun C => ?_
          rw [e, ← hi, pd_X_self, map_one]
        · refine (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)).congr' fun C => ?_
          rw [e, pd_X_ne hi, map_zero]
      exact IsOn.coef h1 (ih _ (a + s) (h.pd0 le_rfl) (sl 0)) (by linarith)
    have t1 : IsOn (fr3 J c) m (fun C => C.sh (pd 1 (F C)) * ofReal (pd i (C.gsh 1))) (Wt (a + c) one1) :=
      IsOn.coef ((isO_pd_gz hJ hc i 0).ofReal (𝕜 := ℂ)) (ih _ a (h.pdz (by decide)) (sl 1)) (by linarith)
    have t2 : IsOn (fr3 J c) m (fun C => C.sh (pd 2 (F C)) * ofReal (pd i (C.gsh 2))) (Wt (a + c) one1) :=
      IsOn.coef ((isO_pd_gz hJ hc i 1).ofReal (𝕜 := ℂ)) (ih _ a (h.pdz (by decide)) (sl 2)) (by linarith)
    have t3 : IsOn (fr3 J c) m (fun C => C.sh (pd 3 (F C)) * ofReal (pd i (C.gsh 3))) (Wt (a + c) one1) := by
      rcases hθ with hθ | hθ
      · refine (isOn_zero' (a := a + c)).congr' fun C => ?_
        have : pd 3 (F C) = 0 := hθ C
        rw [this, map_zero, zero_mul]
      · exact IsOn.coef ((h3 hθ i).ofReal (𝕜 := ℂ)) (ih _ a (h.pdz (by decide)) (Or.inr hθ)) (by linarith)
    refine (((t0.add t1).add t2).add t3).congr' fun C => ?_
    rw [C.pd_sh, Fin.sum_univ_four]

omit hJ in
theorem not_qq_le_one : ¬ qq k ≤ 1 := by have := qq_ge k; omega

/-- The pull-back of a slow function. -/
theorem IsO.sh_slow (hc : 1 ≤ c) (hs : s ≤ c) {F : Fam k 4 ℂ} (h : IsO (fr4 J s) F (Wt a one1))
    (hF : ∀ C, Slow (F C)) : IsO (fr3 J c) (fun C => C.sh (F C)) (Wt a one1) := by
  -- first with cost `max s 1 < λ`, or directly
  by_cases hq : qq k ≤ c
  · -- use the cost `s + 1`
    by_cases hs1 : qq k ≤ s + 1
    · exact isO_iff_forall_isOn.2 fun m => isOn_sh_aux hJ hc hs (fun _ i => by
        have h1 : IsO (fr3 J 1) (fun C => C.sh (rc (C.YY 0))) (Wt 0 one1) :=
          isO_iff_forall_isOn.2 fun m => isOn_sh_aux (s := 1) hJ le_rfl le_rfl
            (fun h' => absurd h' not_qq_le_one) m _ 0 (((isO_YY (s := 0) 0).mono_J hJ le_rfl).ofReal)
            (Or.inl fun C => Slow.rc (C.pd3_YY 0))
        have h2 : IsO (fr3 J 1) (fun C => C.shr (C.YY 0)) (Wt 0 one1) :=
          isO_ofReal.1 (h1.congr' fun C => C.sh_rc _)
        have h3 := (h2.pd3 i).mono3 hc
        have h4 : IsO (fr3 J c) (fun C : Config k => (const C.ν : SF3 ℝ)) (Wt ((qq k : ℤ) - 1) one1) :=
          isO_const_wt ⟨0, Eventually.of_forall fun C => by
            have h := qq_ge k
            rw [pow_zero, one_mul, Real.norm_of_nonneg C.ν_pos.le, C.ν_eq, ← zpow_natCast]
            exact le_of_eq (by congr 1; omega)⟩
        refine (h4.coef_mul h3 (d := c) (by push_cast; have : (qq k : ℤ) ≤ c := by exact_mod_cast hq
                                            linarith)).congr' fun C => ?_
        rw [C.gsh_three, pd_mul, pd_const]; ring) m F a h (Or.inl hF)
    · exact (isO_iff_forall_isOn.2 fun m => isOn_sh_aux (c := s + 1) (s := s) hJ (by omega) (by omega)
        (fun h' => absurd h' hs1) m F a h (Or.inl hF)).mono3 (by omega)
  · exact isO_iff_forall_isOn.2 fun m => isOn_sh_aux hJ hc hs (fun h' => absurd h' hq) m F a h (Or.inl hF)

theorem isO_shr_YY (l : Fin 2) : IsO (fr3 J 1) (fun C => C.shr (C.YY l)) (Wt 0 one1) :=
  isO_ofReal.1 ((IsO.sh_slow hJ (c := 1) (s := 1) le_rfl le_rfl
    (((isO_YY (s := 0) l).mono_J hJ le_rfl).ofReal (𝕜 := ℂ)) fun C => Slow.rc (C.pd3_YY l)).congr'
      fun C => C.sh_rc _)

omit hJ in
theorem isO_ν3 : IsO (fr3 J c) (fun C : Config k => (const C.ν : SF3 ℝ)) (Wt ((qq k : ℤ) - 1) one1) :=
  isO_const_wt ⟨0, Eventually.of_forall fun C => by
    have h := qq_ge k
    rw [pow_zero, one_mul, Real.norm_of_nonneg C.ν_pos.le, C.ν_eq, ← zpow_natCast]
    exact le_of_eq (by congr 1; omega)⟩

/-- The derivatives of the phases cost `λ`. -/
theorem isO_pd_phase (l : Fin 2) (i : Fin 3) :
    IsO (fr3 J (qq k)) (fun C => pd i (const C.ν * C.shr (C.YY l))) (Wt (qq k) one1) := by
  have h := qq_ge k
  refine ((isO_ν3 (J := J) (c := qq k)).coef_mul (((isO_shr_YY hJ l).pd3 i).mono3 (by omega)) (d := qq k)
    (by push_cast; linarith)).congr' fun C => ?_
  rw [pd_mul, pd_const]; ring

/-- **The size of a pull-back** when the derivatives cost `λ`. -/
theorem IsO.sh (hs : s ≤ qq k) {F : Fam k 4 ℂ} (h : IsO (fr4 J s) F (Wt a one1)) :
    IsO (fr3 J (qq k)) (fun C => C.sh (F C)) (Wt a one1) := by
  have hq := qq_ge k
  refine isO_iff_forall_isOn.2 fun m => isOn_sh_aux hJ (by omega) hs (fun _ i => ?_) m F a h (Or.inr le_rfl)
  exact (isO_pd_phase hJ 0 i).congr' fun C => by rw [C.gsh_three]

/-- The size of the phase factors. -/
theorem isO_sh_Eph (ℓ : ℤ) : IsO (fr3 J (qq k)) (fun C => C.sh (C.Eph ℓ)) (Wt 0 one1) := by
  have h0 : Bd (fr3 J (qq k)) [] (fun C => C.sh (C.Eph ℓ)) (Wt 0 one1) :=
    bd_nil_iff.2 ⟨0, Eventually.of_forall fun C p _ => by
      have : C.sh (C.Eph ℓ) p = C.Eph ℓ (fun i => C.gsh i p) := rfl
      rw [this, C.norm_Eph, Wt_one, pow_zero, zpow_zero, one_mul]⟩
  have hd : ∀ i, IsO (fr3 J (qq k)) (fun C => const (Complex.I * ℓ * ((C.k0 : ℝ) : ℂ)) *
      (ofReal (pd i (const C.ν * C.shr (C.YY 1))) : SF3 ℂ)) (Wt (qq k) one1) := fun i => by
    refine (isO_const3 (J := J) (c := qq k) (a := 0) (x := fun C => Complex.I * ℓ * ((C.k0 : ℝ) : ℂ)) ⟨1, ?_⟩).coef_mul
      ((isO_pd_phase hJ 1 i).ofReal (𝕜 := ℂ)) (by linarith)
    filter_upwards [ev_const_le_L (k := k) (|(ℓ : ℝ)| * kmax)] with C hC
    rw [zpow_zero, mul_one, pow_one]
    refine le_trans ?_ hC
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos C.k0_pos,
      Complex.norm_intCast]
    have := (k0_mem C).2
    gcongr
  refine isO_iff_forall_isOn.2 fun m => ?_
  induction m with
  | zero => exact isOn_zero h0
  | succ m ih =>
    refine IsOn.succ3 h0 fun i => ?_
    refine (IsOn.coef (hd i) ih (d := 0 + (qq k : ℤ)) (by linarith)).congr' fun C => ?_
    -- the derivative of the phase factor
    have e1 : pd 3 C.vth = 0 := by rw [Config.vth, pd_mul, pd_const, C.pd3_YY]; ring
    have e2 : C.shr C.vth = const C.k0 * (const C.ν * C.shr (C.YY 1)) := by
      rw [Config.vth, map_mul, map_mul const]
      change const C.ν * const C.k0 * _ = _
      ring
    have e3 : (ofReal (pd i (C.shr C.vth)) : SF3 ℂ) = ∑ l, C.sh (rc (pd l C.vth)) * ofReal (pd i (C.gsh l)) := by
      rw [Config.shr, pd_subst, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]; rfl
    have e4 : pd i (C.sh (C.Eph ℓ)) = const (Complex.I * ℓ) * ofReal (pd i (C.shr C.vth)) * C.sh (C.Eph ℓ) := by
      rw [C.pd_sh, e3, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [C.pd_Eph, map_mul, map_mul, C.sh_const]
      ring
    have e5 : (ofReal (pd i (C.shr C.vth)) : SF3 ℂ) =
        const ((C.k0 : ℝ) : ℂ) * ofReal (pd i (const C.ν * C.shr (C.YY 1))) := by
      rw [e2, pd_mul, pd_const, mul_zero, add_zero, map_mul]; rfl
    rw [e4, e5, map_mul const (Complex.I * ℓ)]
    ring

end Change

end MHD
