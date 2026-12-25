/-
Integrals in `θ` over `(-3, 3)`, as functions that do not depend on `θ`, and the facts about the mode
`(γ, ϖ)` which are needed for the resonant component of Lemma 8.4.
-/
import Mhd.Stage2.LineNonRes

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### Evaluation at `θ = 3` -/

/-- `F(t, z, 3)`. -/
def at3 : Prof →+* Prof := subst ![X 0, X 1, X 2, const 3]

theorem at3_vec (F : Prof) (t x y θ : ℝ) : at3 F ![t, x, y, θ] = F ![t, x, y, 3] := by
  rw [at3, subst_apply]
  congr 1
  ext i; fin_cases i <;> rfl

theorem pd3_at3 (F : Prof) : pd 3 (at3 F) = 0 := by
  rw [at3, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd 3 (X 0)) + _ * ofReal (pd 3 (X 1)) + _ * ofReal (pd 3 (X 2)) +
    _ * ofReal (pd 3 (const (3 : ℝ))) = _
  simp [pd_X]

theorem slow_at3 (F : Prof) : Slow (at3 F) := pd3_at3 F

theorem pd_at3_ne (F : Prof) {i : Fin 4} (hi : i ≠ 3) : pd i (at3 F) = at3 (pd i F) := by
  rw [at3, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd i (X 0)) + _ * ofReal (pd i (X 1)) + _ * ofReal (pd i (X 2)) +
    _ * ofReal (pd i (const (3 : ℝ))) = _
  fin_cases i
  · simp [pd_X]
  · simp [pd_X]
  · simp [pd_X]
  · exact absurd rfl hi

theorem pdw_at3 (F : Prof) {w : List (Fin 4)} (hw : ∀ i ∈ w, i ≠ 3) : pdw w (at3 F) = at3 (pdw w F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [pdw_cons, ih fun j hj => hw j (List.mem_cons_of_mem _ hj), pd_at3_ne _ (hw i (by simp)), pdw_cons]

theorem pdw_at3_zero (F : Prof) {w : List (Fin 4)} (hw : ¬∀ i ∈ w, i ≠ 3) : pdw w (at3 F) = 0 := by
  push Not at hw
  obtain ⟨i, hi, rfl⟩ := hw
  have hperm : w.Perm (w.erase 3 ++ [3]) :=
    (List.perm_cons_erase hi).trans (List.perm_append_singleton _ _).symm
  rw [pdw_perm hperm, pdw_append, pdw_singleton, pd3_at3, pdw_zero]

theorem SupZ.at3 {R : ℝ} {F : Prof} (h : SupZ R F) : SupZ R (at3 F) :=
  fun t x y θ hxy => by rw [at3_vec]; exact h _ _ _ _ hxy

theorem IsO.at3 {J : Config k → Set ℝ} {s : ℕ} {F : Fam k 4 ℂ} {b : ℤ} (h : IsO (fr4 J s) F (Wt b one1)) :
    IsO (fr4 J s) (fun C => MHD.at3 (F C)) (Wt b one1) := by
  intro w
  by_cases hw : ∀ i ∈ w, i ≠ 3
  · obtain ⟨N, hN⟩ := h w
    refine ⟨N, ?_⟩
    filter_upwards [hN] with C h1 p hp
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [pdw_at3 _ hw, at3_vec, Wt_one]
    exact (h1 ![t, x, y, 3] hp).trans (le_of_eq (by rw [Wt_one]))
  · refine ⟨0, Eventually.of_forall fun C p _ => ?_⟩
    have h1 := (wcost_pos ((fr4 J s).cost_pos C) w).le
    have h2 := (Λz_pos C b).le
    rw [pdw_at3_zero _ hw, Wt_one]
    simp only [coe_zero, Pi.zero_apply, norm_zero, pow_zero, mul_one]
    exact mul_nonneg h1 h2

theorem prim3_vec (a : ℝ) (F : Prof) (t x y θ : ℝ) :
    prim 3 a F ![t, x, y, θ] = ∫ u in a..θ, F ![t, x, y, u] := by
  rw [prim_apply]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have e : Function.update (![t, x, y, θ] : Pt 4) 3 s = ![t, x, y, s] := by
    ext i; fin_cases i <;> simp
  exact congrArg _ e

theorem cont3 (F : Prof) (t x y : ℝ) : Continuous fun u : ℝ => F ![t, x, y, u] := by
  refine F.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

/-! ### The mode -/

theorem UB.const_of {z : Config k → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᶠ C in ev k, ‖z C‖ ≤ B) :
    UB (fun C => (const (z C) : SF ℝ ℂ)) := by
  intro n
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with C hC θ _
  cases n with
  | zero => exact hC
  | succ n => rw [itd_const_succ]; simpa using hB

/-- The facts about the mode that hold eventually. -/
theorem ev_mode : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ C : Config k in ev k, c₂ * C.μ ≤ ‖sig C.μ‖ ∧
    c₂ ≤ ‖Jo (kap0 C.μ) C.μ 0‖ ∧ cr (gam C.μ) = gam C.μ ∧ gam C.μ 0 = 1 := by
  obtain ⟨c, μ₅, hc, hμ₅, -, h5⟩ := exists_sig_ge
  obtain ⟨A, c', μ₂, hY⟩ := exists_YnBounds kmax kmin_le_kmax
  obtain ⟨μ₁, hμ₁, -, h1⟩ := exists_kap0
  refine ⟨min c c', lt_min hc hY.c_pos, ?_⟩
  filter_upwards [ev_μ_le (k := k) hμ₅, ev_μ_le (k := k) hY.μ_pos, ev_μ_le (k := k) hμ₁] with C a1 a2 a3
  have hμ := C.μ_pos
  have ab : |C.μ| = C.μ := abs_of_pos hμ
  obtain ⟨k1, k2⟩ := kap0_mem C.μ
  have hJ := hY.Jo_ne k1 k2 (by rw [ab]; exact a2)
  refine ⟨?_, (min_le_right _ _).trans (hY.ne _ _ k1 k2 (by rw [ab]; exact a2)), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hμ.le).trans (h5 _ hμ a1)
  · exact gam_symm (Fw_kap0 (h1 _ (by rw [ab]; exact a3))) hJ
  · exact yn_zero hJ

theorem kmax_pos : 0 < kmax := kmin_pos.trans_le kmin_le_kmax

theorem ev_μ_abs : ∀ᶠ C : Config k in ev k, |C.μ| ≤ 1 := by
  filter_upwards [ev_μ_le (k := k) one_pos] with C h
  rwa [abs_of_pos C.μ_pos]

theorem abs_k0_le (μ : ℝ) : |kap0 μ| ≤ kmax := by
  rw [abs_of_pos (kap0_pos μ)]; exact (kap0_mem μ).2

theorem UB_gam : UB (fun C : Config k => gam C.μ) := by
  obtain ⟨c₂, hc₂, hm⟩ := ev_mode (k := k)
  have h1 : UB (fun C : Config k => Jo (kap0 C.μ) C.μ) := by
    intro n
    obtain ⟨B, h0, hB⟩ := exists_bound_Jo kmax kmax_pos.le n
    refine ⟨B, h0, ?_⟩
    filter_upwards [ev_μ_abs (k := k)] with C h θ hθ using hB _ _ _ (abs_k0_le _) h hθ
  refine (UB.const_of (z := fun C : Config k => (Jo (kap0 C.μ) C.μ 0)⁻¹) (B := c₂⁻¹) (by positivity) ?_).mul h1
  filter_upwards [hm] with C h
  rw [norm_inv]; exact inv_anti₀ hc₂ h.2.1

theorem UB_VpC : UB (fun C : Config k => Vp C.μ) := by
  intro n
  obtain ⟨B, h0, hB⟩ := exists_bound_Vp n
  refine ⟨B, h0, ?_⟩
  filter_upwards [ev_μ_abs (k := k)] with C h θ _ using hB _ θ h

theorem UB_DiC : UB (fun C : Config k => Di C.μ) := by
  intro n
  obtain ⟨B, h0, hB⟩ := exists_bound_Di n
  refine ⟨B, h0, ?_⟩
  filter_upwards [ev_μ_abs (k := k)] with C h θ hθ using hB _ θ h hθ

theorem UB_chs : UB (fun C : Config k => chs C.μ) := by
  intro n
  obtain ⟨B, h0, hB⟩ := exists_bound_chs n
  refine ⟨B, h0, ?_⟩
  filter_upwards [ev_μ_abs (k := k)] with C h θ hθ using hB _ θ h hθ

theorem UB.neg {f : Config k → SF ℝ ℂ} (hf : UB f) : UB (fun C => -f C) := by
  have h := (UB.const_of (k := k) (z := fun _ => (-1 : ℂ)) (B := 1) zero_le_one
    (Eventually.of_forall fun _ => by simp)).mul hf
  have e : (fun C : Config k => const (-1 : ℂ) * f C) = fun C => -f C := by
    funext C; rw [map_neg, map_one, neg_one_mul]
  rwa [e] at h

theorem UB_vpi : UB (fun C : Config k => vpi C.μ) := (UB_VpC.mul UB_gam).neg

/-! ### The cut-off of the mode -/

theorem gcut_congr' {χ χ' : SF ℝ ℂ} (y : SF ℝ ℂ) {θ : ℝ} (h : ⇑χ =ᶠ[𝓝 θ] ⇑χ') :
    ⇑(gcut χ y) =ᶠ[𝓝 θ] ⇑(gcut χ' y) := by
  filter_upwards [h.eventuallyEq_nhds] with u hu using gcut_congr y hu

theorem chcC_near_left {L θ : ℝ} (h : θ < L - 1) : ⇑(chcC L) =ᶠ[𝓝 θ] ⇑(cr (kpl L)) := by
  filter_upwards [Iio_mem_nhds h] with u hu
  rw [cr_apply, kpl_apply, Complex.conj_ofReal]
  change ((chic L u : ℝ) : ℂ) = _
  rw [chic_apply, stF_one (x := L - u) (by linarith [mem_Iio.1 hu]), one_mul]
  congr 2; ring

theorem gcut_const_mul (χ y : SF ℝ ℂ) (c : ℂ) : gcut χ (const c * y) = const c * gcut χ y := by
  rw [gcut, gcut, d1_const_mul]; ring

/-- The cut-off of the mode is negligible. -/
theorem negl_gcut_gam : Negl (fun C : Config k => (lift 3 (gcut (chcC C.L) (gam C.μ)) : Prof)) := by
  obtain ⟨c₂, hc₂, hm⟩ := ev_mode (k := k)
  refine negl_lift3 fun n m => ?_
  have hal : ∀ C : Config k, c1 ≤ C.k0 := fun C => (k0_mem C).1
  filter_upwards [hm, ev_const_le_L (k := k) c₂⁻¹, ev_const_le_L (k := k) 8,
    negl_tail (k := k) (a := fun C => C.k0) (y := fun C => Jo (kap0 C.μ) C.μ) kmax_pos.le hal
      (fun C => (k0_mem C).2) (fun C θ hθ => Jo_tail _ _ hθ) n (m + 1)] with C h1 h2 hL h3 θ
  have hΛ := C.Λ_pos
  have hLΛ : C.L ≤ C.Λ := by
    have := C.L_pow_le_Λ (n := 1) (by have := C.hQ₁; omega)
    rwa [pow_one] at this
  -- the right side
  have key : ∀ θ, ‖itd n (gcut (kpl C.L) (gam C.μ)) θ‖ ≤ (C.Λ ^ m)⁻¹ := by
    intro θ
    rw [gam, yn, gcut_const_mul, itd_const_mul]
    change ‖(Jo (kap0 C.μ) C.μ 0)⁻¹ * _‖ ≤ _
    rw [norm_mul, norm_inv]
    have h4 : ‖Jo (kap0 C.μ) C.μ 0‖⁻¹ ≤ C.Λ := (inv_anti₀ hc₂ h1.2.1).trans (h2.trans hLΛ)
    calc _ ≤ C.Λ * (C.Λ ^ (m + 1))⁻¹ := by gcongr; exact h3 θ
      _ = _ := by rw [pow_succ]; field_simp
  rcases lt_or_ge θ 0 with hθ | hθ
  · have e := gcut_congr' (gam C.μ) (chcC_near_left (L := C.L) (θ := θ) (by linarith))
    have e2 : gcut (cr (kpl C.L)) (gam C.μ) = cr (gcut (kpl C.L) (gam C.μ)) := by
      have := gcut_cr (kpl C.L) (gam C.μ)
      rwa [h1.2.2.1] at this
    rw [(itd_congr e n).eq_of_nhds, e2, norm_itd_cr]
    exact key _
  · have e := gcut_congr' (gam C.μ) (chcC_near_right (L := C.L) (θ := θ) (by linarith))
    rw [(itd_congr e n).eq_of_nhds]
    exact key _

/-- In the central part the cut-off error vanishes. -/
theorem gcut_chcC_zero {L θ : ℝ} (h : |θ| < L - 1) (y : SF ℝ ℂ) : gcut (chcC L) y θ = 0 := by
  have e : ⇑(chcC L) =ᶠ[𝓝 θ] ⇑(const 1 : SF ℝ ℂ) := by
    have ho : IsOpen {u : ℝ | |u| < L - 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds h] with u hu
    change ((chic L u : ℝ) : ℂ) = 1
    rw [chic_one (le_of_lt hu), Complex.ofReal_one]
  have e1 : d1 (const 1 : SF ℝ ℂ) = const 0 := by rw [d1, D_const, map_zero]
  have e2 : d1 (const 0 : SF ℝ ℂ) = const 0 := by rw [d1, D_const, map_zero]
  rw [gcut_congr y e, gcut, e1, e2]
  simp

end MHD
