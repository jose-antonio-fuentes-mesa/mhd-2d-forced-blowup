/-
Section 8.1 of the paper: the short window of time `(t_B, t_f)`, `t_f = t_B + Λ^{-180}`, and the
freezing of the coefficients (Lemma 8.1).
-/
import Mhd.Stage1.Main
import Mhd.Shear.Uniform

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-- The length `Λ^{-180}` of the second stage. -/
@[irreducible] def del : ℝ := (C.Λ ^ 180)⁻¹
theorem del_eq' : C.del = (C.Λ ^ 180)⁻¹ := by unfold del; rfl
theorem inv_pow_eq (n : ℕ) : (C.Λ ^ n)⁻¹ = C.Λ ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast]
theorem del_eq : C.del = C.Λ ^ (-180 : ℤ) :=
  C.del_eq'.trans ((C.inv_pow_eq 180).trans
    (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num : (-((180 : ℕ) : ℤ)) = -180)))
theorem del_pos : 0 < C.del := lt_of_lt_of_eq (Λz_pos C (-180)) C.del_eq.symm
theorem del_le : C.del ≤ C.Λ⁻¹ := by
  have h : C.Λ ^ (-180 : ℤ) ≤ C.Λ ^ (-1 : ℤ) := Λz_le C (by norm_num)
  have e : C.Λ ^ (-1 : ℤ) = C.Λ⁻¹ := zpow_neg_one _
  exact C.del_eq.le.trans (h.trans e.le)

/-- The final time `t_f = t_B + Λ^{-180}` of the second stage. -/
def tf : ℝ := C.tB + C.del

theorem tB_lt_tf : C.tB < C.tf := by have := C.del_pos; rw [tf]; linarith

theorem tf_lt_tb : C.tf ≤ C.tb := by
  have h1 := C.tB_lt_tb
  have h2 := C.del_le
  have h3 := C.Λinv_le
  rw [tf]; linarith

end Config

/-- The interval of times of the second stage. -/
def J2 : Config k → Set ℝ := fun C => Ioo C.tB C.tf

theorem J2_sub (C : Config k) : J2 C ⊆ J1 C := fun _ ht =>
  ⟨(tB_mem_J1 C).1.trans ht.1.le, ht.2.trans_le C.tf_lt_tb⟩

theorem ev_J2_sub : ∀ᶠ C in ev k, J2 C ⊆ C.Ia := Eventually.of_forall fun C _ ht => J1_sub C (J2_sub C ht)

/-- The frame of the second stage: the region `t_B < t < t_f`, and derivatives in time that cost
`Λ^150`. -/
abbrev F2 : Frame k 4 := fr4 J2 150

section Classes

variable {𝕜 : Type*} [RCLike 𝕜] {a b d : ℤ} {F G : Fam k 4 𝕜}

theorem wle_ww_one {𝓕 : Frame k 4} : WLe 𝓕 (ww : Weight k 4) one1 :=
  .of_le (Eventually.of_forall fun C _ _ => C.wf_le_one _)

/-- A function which is `O(Λ^a)` in the first stage is also `O(Λ^a)` in the second. -/
theorem IsO.toJ2 (h : IsO (fr4 J1 1) F (Wt a one1)) : IsO F2 F (Wt a one1) :=
  h.mono_J (Eventually.of_forall J2_sub) (by norm_num)

theorem IsO.wwToJ2 (h : IsO (fr4 J1 1) F (Wt a ww)) : IsO F2 F (Wt a one1) := (h.wt_mono wle_ww_one).toJ2

/-- After `t_B` there are no pulses: `𝗉 = 𝗐 = 1`. -/
theorem IsO.wpwToJ2 (h : IsO (fr4 J1 1) F (Wt a wpw)) : IsO F2 F (Wt a one1) := by
  have h1 : IsO F2 F (Wt a wpw) := h.mono_J (Eventually.of_forall J2_sub) (by norm_num)
  refine h1.wt_mono (.of_le (Eventually.of_forall fun C p hp => le_of_eq ?_))
  have ht : C.tB < p 0 := hp.1.1
  rw [wpw, C.pf_last ht, C.wf_last ht, one_mul]; rfl

/-- Primitives in time from `t_B` gain a factor `Λ^{-150}`. -/
theorem IsO.prim2 (h : IsO F2 F (Wt a one1)) (hd : a - 150 ≤ d) :
    IsO F2 (fun C => SF.prim 0 C.tB (F C)) (Wt d one1) := by
  have hup : ∀ (p : Pt 4) (x : ℝ), (Function.update p 0 x) 0 = x := fun p x => Function.update_self _ _ _
  have h1 : IsO F2 (fun C => SF.prim 0 C.tB (F C)) (Wt (a - 150) one1) := by
    refine h.prim (Eventually.of_forall fun C p hp s hs => ?_) (Eventually.of_forall fun C p _ => ?_) ?_ ?_
    · rw [uIoc_of_le hp.1.1.le] at hs
      refine ⟨?_, ?_, ?_⟩
      · rw [hup]; exact ⟨hs.1, hs.2.trans_lt hp.1.2⟩
      · rw [Function.update_of_ne (by decide)]; exact hp.2.1
      · rw [Function.update_of_ne (by decide)]; exact hp.2.2
    · simp only [Wt_one]; exact intervalIntegrable_const
    · refine ⟨0, Eventually.of_forall fun C p hp => ?_⟩
      have hz := Λz_pos C a
      have ht1 : C.tB < p 0 := hp.1.1
      have ht2 : p 0 < C.tf := hp.1.2
      simp only [Wt_one, intervalIntegral.integral_const, smul_eq_mul]
      rw [abs_mul, abs_of_pos hz, abs_of_pos (by linarith), pow_zero, one_mul]
      have h2 : p 0 - C.tB ≤ C.del := by rw [Config.tf] at ht2; linarith
      calc (p 0 - C.tB) * C.Λ ^ a ≤ C.del * C.Λ ^ a := by gcongr
        _ = C.Λ ^ (-180 + a) := by rw [C.del_eq, Λz_add]
        _ ≤ _ := Λz_le C (by linarith)
    · refine .of_le (Eventually.of_forall fun C p _ => le_of_eq ?_)
      rw [fr4_cost_zero, Wt_one, Wt_one, ← zpow_natCast, ← Λz_add]
      congr 1; push_cast; ring
  exact h1.up hd

/-- `F - F(t_B) = ∫_{t_B}^t ∂ₜF`. -/
theorem sub_frz (t₀ : ℝ) (F : SF (Pt 4) 𝕜) : F - frz t₀ F = prim 0 t₀ (pd 0 F) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have e : ∀ s, Function.update (![t, x, y, θ] : Pt 4) 0 s = ![s, x, y, θ] := by
    intro s; ext i; fin_cases i <;> simp
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F ![s, x, y, θ]) (pd 0 F ![s, x, y, θ]) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (![s, x, y, θ] : Pt 4)) (Pi.single 0 1) s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_id' s
      · simpa using hasDerivAt_const s x
      · simpa using hasDerivAt_const s y
      · simpa using hasDerivAt_const s θ
    exact (F.differentiableAt _).hasFDerivAt.comp_hasDerivAt s h1
  have hc : Continuous fun s : ℝ => pd 0 F ![s, x, y, θ] := by
    refine (pd 0 F).continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
    (fun s _ => hd s) (hc.intervalIntegrable _ _)
  rw [prim_apply]
  simp only [e]
  change F ![t, x, y, θ] - frz t₀ F ![t, x, y, θ] = _
  rw [frz_vec]
  exact h2.symm

/-- **Lemma 8.1 (freezing).** -/
theorem IsO.freeze (h : IsO (fr4 J1 1) F (Wt a one1)) (hd : a - 149 ≤ d) :
    IsO F2 (fun C => F C - MHD.frz C.tB (F C)) (Wt d one1) := by
  refine ((h.pd0 (d := a + 1) (by norm_num)).toJ2.prim2 (d := d) (by linarith)).congr' fun C => ?_
  exact (sub_frz _ _).symm

/-- Functions frozen at `t_B`. -/
theorem IsO.frzB (h : IsO (fr4 J1 1) F (Wt a one1)) : IsO F2 (fun C => MHD.frz C.tB (F C)) (Wt a one1) :=
  h.frz (Eventually.of_forall tB_mem_J1) ⟨0, Eventually.of_forall fun C p _ => by
    rw [pow_zero, one_mul]; exact le_rfl⟩ (Eventually.of_forall fun _ _ _ => zero_le_one)

end Classes

/-! ### Negligible functions -/

/-- `F` is `O(Λ^{-n})` in the second stage for every `n`. -/
def Negl (F : Fam k 4 ℂ) : Prop := ∀ n : ℤ, IsO F2 F (Wt n one1)

section Negligible

variable {F G : Fam k 4 ℂ} {a : ℤ}

theorem one1_nonneg : ∀ᶠ C in ev k, ∀ p ∈ (F2 (k := k)).R C, 0 ≤ one1 C p :=
  Eventually.of_forall fun _ _ _ => zero_le_one

theorem Negl.zero : Negl (fun _ => 0 : Fam k 4 ℂ) := fun _ => isO_zero_wt one1_nonneg
theorem Negl.add (h : Negl F) (h' : Negl G) : Negl (fun C => F C + G C) := fun n => (h n).add (h' n)
theorem Negl.neg (h : Negl F) : Negl (fun C => -F C) := fun n => (h n).neg
theorem Negl.sub (h : Negl F) (h' : Negl G) : Negl (fun C => F C - G C) := fun n => (h n).sub (h' n)
theorem Negl.congr' (h : Negl F) (e : ∀ C, F C = G C) : Negl G := fun n => (h n).congr' e
theorem Negl.congr (h : Negl F)
    (e : ∀ᶠ C in ev k, ∀ p ∈ (F2 (k := k)).R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(G C)) : Negl G := fun n => (h n).congr e
theorem Negl.sum {ι : Type*} {s : Finset ι} {F : ι → Fam k 4 ℂ} (h : ∀ i ∈ s, Negl (F i)) :
    Negl (fun C => ∑ i ∈ s, F i C) := fun n => IsO.sum (by
      filter_upwards [one1_nonneg (k := k)] with C hC p hp
      exact mul_nonneg (Λz_pos C n).le (hC p hp)) fun i hi => h i hi n
theorem Negl.mul_left (h : Negl F) (hG : IsO F2 G (Wt a one1)) : Negl (fun C => G C * F C) := fun n =>
  hG.coef_mul (h (n - a)) (by linarith)
theorem Negl.mul_right (h : Negl F) (hG : IsO F2 G (Wt a one1)) : Negl (fun C => F C * G C) := fun n =>
  (h (n - a)).mul_coef hG (by linarith)
theorem Negl.pd (h : Negl F) (i : Fin 4) : Negl (fun C => SF.pd i (F C)) := fun n => by
  by_cases hi : i = 0
  · subst hi; exact (h (n - 150)).pd0 (by norm_num)
  · exact (h n).pdz hi

end Negligible

/-! ### The coefficients at the time `t_B` -/

namespace Config

variable (C : Config k)

theorem Ψ_tB (i j : Fin 2) : C.Ψ i j C.tB = if i = j then 1 else 0 := C.lin.init i j

theorem frz_psii (i j : Fin 2) : frz C.tB (C.psii i j) = const (if i = j then 1 else 0) := by
  have h : ∀ i j, frz C.tB (C.psi i j) = const (if i = j then 1 else 0) := fun i j => by
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [frz_vec]; exact C.Ψ_tB i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · change frz C.tB (-C.psi 0 1) = _
    rw [map_neg, h]; simp
  · change frz C.tB (-C.psi 1 0) = _
    rw [map_neg, h]; simp
  · exact h 0 0

theorem frz_gm (i j : Fin 2) : frz C.tB (C.gm i j) = const (if i = j then 1 else 0) := by
  rw [gm, map_add, map_mul, map_mul, frz_psii, frz_psii, frz_psii, frz_psii, ← map_mul, ← map_mul,
    ← map_add]
  congr 1
  fin_cases i <;> fin_cases j <;> simp

/-- `p_a = ∂_{z_a} Y₂`. -/
def pa (c : Fin 2) : SF (Pt 4) ℝ := pd (zi c) (C.YY 1)

theorem frz_YY (c : Fin 2) : frz C.tB (C.YY c) = X (zi c) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [frz_vec, C.YY_tB c rfl]
  rcases zi_cases c with h | h <;> rw [h] <;> rfl

theorem frz_ya (c : Fin 2) : frz C.tB (C.ya c) = const (if c = 0 then 1 else 0) := by
  rw [ya, ← pd_frz_ne _ _ (zi_ne_zero c), frz_YY]
  fin_cases c <;> simp [zi, pd_X]

theorem frz_pa (c : Fin 2) : frz C.tB (C.pa c) = const (if c = 1 then 1 else 0) := by
  rw [pa, ← pd_frz_ne _ _ (zi_ne_zero c), frz_YY]
  fin_cases c <;> simp [zi, pd_X]

theorem slow_pa (c : Fin 2) : Slow (rc (C.pa c)) := by
  rw [Slow, pd_ofReal, pa, pd_comm, pd3_YY, map_zero, map_zero]

theorem pd_pa (a b : Fin 2) : pd (zi b) (C.pa a) = pd (zi a) (C.pa b) := pd_comm _ _ _

theorem rfl4_pa (c : Fin 2) : rfl4 (C.pa c) = C.pa c := by
  have h := pd_rfl4_ne (C.YY 1) (zi_ne_zero c)
  rw [rfl4_YY, map_neg] at h
  exact (neg_injective h).symm

end Config

/-- The coefficients are constants up to `O(Λ^{-149})`. -/
theorem isO_sub_frz {F : Fam k 4 ℝ} {c : ℝ} (h : IsO (fr4 J1 1) F (Wt 0 one1))
    (hc : ∀ C, frz C.tB (F C) = const c) : IsO F2 (fun C => F C - const c) (Wt (-149) one1) :=
  (h.freeze (by norm_num)).congr' fun C => by rw [hc]

theorem isO_gm_sub (i j : Fin 2) :
    IsO F2 (fun C : Config k => C.gm i j - const (if i = j then 1 else 0)) (Wt (-149) one1) :=
  isO_sub_frz (isO_gm ev_J1_sub i j) fun C => C.frz_gm i j

theorem isO_ya_sub2 (c : Fin 2) :
    IsO F2 (fun C : Config k => C.ya c - const (if c = 0 then 1 else 0)) (Wt (-149) one1) :=
  isO_sub_frz (isO_ya (s := 0) ev_J1_sub c) fun C => C.frz_ya c

theorem isO_pa1 (c : Fin 2) : IsO (fr4 J1 1) (fun C : Config k => C.pa c) (Wt 0 one1) :=
  ((isO_YY (k := k) (s := 0) 1).pdz (zi_ne_zero c)).mono_J ev_J1_sub le_rfl

theorem isO_pa_sub2 (c : Fin 2) :
    IsO F2 (fun C : Config k => C.pa c - const (if c = 1 then 1 else 0)) (Wt (-149) one1) :=
  isO_sub_frz (isO_pa1 c) fun C => C.frz_pa c

end MHD
