/-
Section 8.1 of the paper, (8.1): the base flow in the second stage.
-/
import Mhd.Stage2.StreamL

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### Operators and freezing -/

theorem frz_const {𝕜 : Type*} [RCLike 𝕜] (t₀ : ℝ) (c : 𝕜) : frz t₀ (const c) = const c := rfl

theorem frz_ofReal (t₀ : ℝ) (F : SF (Pt 4) ℝ) : frz t₀ (rc F) = rc (frz t₀ F) := rfl

theorem frz_kerOp3 (t₀ a b : ℝ) (K : SF ℝ ℂ) (F : Prof) : frz t₀ (kerOp 3 a b K F) = kerOp 3 a b K (frz t₀ F) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [frz_vec, kerOp3_vec, kerOp3_vec]
  simp only [frz_vec]

theorem rc_one' : (rc (1 : SF (Pt 4) ℝ) : Prof) = 1 := map_one (SF.ofReal : SF (Pt 4) ℝ →+* Prof)
theorem rc_zero' : (rc (0 : SF (Pt 4) ℝ) : Prof) = 0 := map_zero (SF.ofReal : SF (Pt 4) ℝ →+* Prof)

namespace Config

variable {C : Config k}

theorem frz_In (t₀ : ℝ) (F : Prof) : frz t₀ (C.In F) = C.In (frz t₀ F) := frz_kerOp3 _ _ _ _ _
theorem frz_av (t₀ : ℝ) (F : Prof) : frz t₀ (C.av F) = C.av (frz t₀ F) := frz_kerOp3 _ _ _ _ _

theorem frz_kap : frz C.tB C.kap = 1 := by
  have h : ∀ i j, frz C.tB (C.psi i j) = const (if i = j then 1 else 0) := fun i j => by
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [frz_vec]; exact C.Ψ_tB i j
  rw [kap_eq, map_add, map_mul, map_mul, h, h, ite_eq_left rfl, ite_eq_right (by decide), map_one, map_zero]
  ring

theorem frz_kapi : frz C.tB C.kapi = 1 := by
  have h := congrArg (frz C.tB) C.kap_mul_kapi
  rwa [map_mul, frz_kap, one_mul, map_one] at h

/-- `d₁` at the time `t_B`. -/
theorem frz_dd0 (F : Prof) : frz C.tB (C.dd 0 F) = pd 3 (frz C.tB F) + const ((C.ν⁻¹ : ℝ) : ℂ) * pd 1 (frz C.tB F) := by
  have e : frz C.tB (rc (C.ya 0) : Prof) = 1 := by
    rw [frz_ofReal, frz_ya, ite_eq_left rfl, map_one, rc_one']
  rw [dd_eq, map_add, map_mul, map_mul, e, one_mul, frz_const, pd_frz_ne _ _ (by decide),
    pd_frz_ne _ _ (by decide)]
  rfl

/-- `d₂` at the time `t_B`. -/
theorem frz_dd1 (F : Prof) : frz C.tB (C.dd 1 F) = const ((C.ν⁻¹ : ℝ) : ℂ) * pd 2 (frz C.tB F) := by
  have e : frz C.tB (rc (C.ya 1) : Prof) = 0 := by
    rw [frz_ofReal, frz_ya, ite_eq_right (by decide), map_zero, rc_zero']
  rw [dd_eq, map_add, map_mul, map_mul, e, zero_mul, zero_add, frz_const, pd_frz_ne _ _ (by decide)]
  rfl

theorem frz_K2 (F : Prof) : frz C.tB (C.K2 F) = C.In (C.In (frz C.tB F)) := by
  rw [K2, map_mul, frz_ofReal, frz_kapi, rc_one', one_mul, frz_In, frz_In]

/-- `𝓛_r` at the time `t_B`. -/
theorem frz_lr (F : Prof) : frz C.tB (C.lr F) = const ((C.ν⁻¹ : ℝ) : ℂ) * (2 * pd 1 (pd 3 (frz C.tB F)) +
    const ((C.ν⁻¹ : ℝ) : ℂ) * (pd 1 (pd 1 (frz C.tB F)) + pd 2 (pd 2 (frz C.tB F)))) := by
  have g : ∀ a b, frz C.tB (rc (C.gm a b) : Prof) = const ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) := fun a b => by
    rw [frz_ofReal, frz_gm]; rfl
  have e2 : frz C.tB (2 : Prof) = 2 := map_ofNat _ 2
  have hc : ∀ (i : Fin 4) (c : ℂ) (G : Prof), pd i (const c * G) = const c * pd i G := fun i c G => by
    rw [pd_mul, pd_const, mul_zero, add_zero]
  rw [lr, lp_eq, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, g, g, g,
    ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, frz_dd0, frz_dd0, frz_dd1, frz_dd1, frz_ofReal,
    frz_kap, Complex.ofReal_one, Complex.ofReal_zero, map_one, map_zero, rc_one', map_add, map_add, hc, hc, hc,
    ← pd_frz_ne _ _ (by decide), ← pd_frz_ne _ _ (by decide), pd_comm 3 1]
  ring

end Config

/-! ### The base flow at the time `t_B` -/

section Base

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ} {a d : ℤ}

theorem ev_J1 : ∀ᶠ C in ev k, J1 C ⊆ C.Ia := ev_J1_sub

/-- Multiplication by `ν⁻¹` in the second stage. -/
theorem IsO.νi2 {F : Fam k 4 ℂ} (h : IsO F2 F (Wt a one1)) (hd : a ≤ d + 360) :
    IsO F2 (fun C => const ((C.ν⁻¹ : ℝ) : ℂ) * F C) (Wt (d - 149) one1) := by
  have hq := qq_ge k
  exact h.νinv_mul (by omega)

/-- The functions `Ξ_i`, `i ≥ 1`, at the time `t_B`. -/
theorem isO_frz_NS (h : IsO (fr4 J1 1) Z (Wt 0 one1)) :
    IsO F2 (fun C => frz C.tB (C.NS (Z C)) - C.In (C.In (frz C.tB (Z C)))) (Wt (-149) one1) := by
  have hX : ∀ i, IsO F2 (fun C => frz C.tB (C.Xi (Z C) i)) (Wt 0 one1) := fun i =>
    ((h.Xi (s := 0) ev_J1_sub thInd_one i).up (by linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)])).frzB
  have h1 : ∀ i, IsO F2 (fun C => frz C.tB (C.Xi (Z C) (i + 1))) (Wt (-149) one1) := fun i => by
    have p := hX i
    have p1 := (isO_numeral (2 : ℂ)).coef_mul ((p.pdz (i := 3) (by decide)).pdz (i := 1) (by decide)) (d := 0) (by norm_num)
    have p2 := (((p.pdz (i := 1) (by decide)).pdz (i := 1) (by decide)).add
      ((p.pdz (i := 2) (by decide)).pdz (i := 2) (by decide))).νi2 (d := 149) (by norm_num)
    have p3 := (p1.add (p2.up (by norm_num))).νi2 (d := 0) (by norm_num)
    refine ((p3.In thInd_one).In thInd_one).neg.of_eq (by norm_num) |>.congr' fun C => ?_
    have e2 : (const (2 : ℂ) : Prof) = 2 := map_ofNat const 2
    rw [Config.Xi_succ, map_neg, Config.frz_K2, Config.frz_lr, e2]
  refine (IsO.sum (F := fun i C => frz C.tB (C.Xi (Z C) (i + 1))) (s := Finset.range (JJ k)) (h1 0).nonneg
    fun i _ => h1 i).congr' fun C => ?_
  rw [Config.NS, Finset.sum_range_succ', map_add, map_sum, Config.Xi_zero, Config.frz_K2]; ring

/-- The cut-offs in `z`. -/
def czz : Prof := rc (cutz (1 / 4) (3 / 8))

theorem isO_czz {J : Config k → Set ℝ} {s : ℕ} : IsO (fr4 J s) (fun _ => czz) (Wt 0 one1) :=
  (isO_cutz (1 / 4) (3 / 8)).ofReal

theorem czz_one {t x y θ : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) : czz ![t, x, y, θ] = 1 := by
  change ((cutz (1 / 4) (3 / 8) ![t, x, y, θ] : ℝ) : ℂ) = 1
  rw [cutz_vec, cut_eq_one (by norm_num) (by norm_num) hx, cut_eq_one (by norm_num) (by norm_num) hy]; simp

theorem czz_zero {t x y θ : ℝ} (h : 3 / 8 ≤ |x| ∨ 3 / 8 ≤ |y|) : czz ![t, x, y, θ] = 0 := by
  change ((cutz (1 / 4) (3 / 8) ![t, x, y, θ] : ℝ) : ℂ) = 0
  rw [cutz_vec]
  rcases h with h | h
  · rw [cut_eq_zero (by norm_num) (by norm_num) h]; simp
  · rw [cut_eq_zero (s := y) (by norm_num) (by norm_num) h]; simp

theorem czz_mul {F : Prof} (h : SupZ (1 / 4) F) : czz * F = F := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [coe_mul, Pi.mul_apply]
  by_cases hxy : 1 / 4 < |x| ∨ 1 / 4 < |y|
  · rw [h t x y θ hxy, mul_zero]
  · rw [not_or, not_lt, not_lt] at hxy
    rw [czz_one hxy.1 hxy.2, one_mul]

/-- The cut-off `1` for `|θ| ≤ 3`, `0` for `|θ| ≥ 4`. -/
def k4 : Prof := rc (lift 3 (cut 3 4))
/-- `U₀`, near the rings. -/
def uloc : Prof := rc (lift 3 (U0 * cut 4 5))
/-- `W₀'`. -/
def wloc : Prof := rc (lift 3 (d1 W0))
/-- The function `θ`. -/
def idt : SF ℝ ℝ := ⟨fun θ => θ, contDiff_id⟩
/-- `θ`, near the rings. -/
def tloc : Prof := rc (lift 3 (idt * cut 3 4))

theorem supT_k4 : SupT 5 k4 := fun t x y θ h => by
  change ((cut 3 4 θ : ℝ) : ℂ) = 0
  rw [cut_eq_zero (by norm_num) (by norm_num) (by linarith)]; simp
theorem supT_uloc : SupT 5 uloc := fun t x y θ h => by
  change ((U0 θ * cut 4 5 θ : ℝ) : ℂ) = 0
  rw [cut_eq_zero (by norm_num) (by norm_num) h.le]; simp
theorem supT_wloc : SupT 5 wloc := fun t x y θ h => by
  change ((d1 W0 θ : ℝ) : ℂ) = 0
  rw [d1_W0_zero (Or.inr (by linarith))]; simp
theorem supT_tloc : SupT 5 tloc := fun t x y θ h => by
  change ((θ * cut 3 4 θ : ℝ) : ℂ) = 0
  rw [cut_eq_zero (by norm_num) (by norm_num) (by linarith)]; simp

/-- A fixed function of `θ` with compact support is `O(1)`. -/
theorem isO_fixed {f : SF ℝ ℝ} {R : ℝ} (h : ∀ θ, R < |θ| → f θ = 0) {J : Config k → Set ℝ} {s : ℕ} :
    IsO (fr4 J s) (fun _ => (rc (lift 3 f) : Prof)) (Wt 0 one1) := by
  have h1 : IsO (fr4 J s) (fun _ : Config k => (lift 3 f : SF (Pt 4) ℝ)) (Wt 0 one1) := by
    refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun n => ?_
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-R : ℝ)) (b := R)).exists_bound_of_continuousOn
      (itd n f).continuous.continuousOn
    refine ⟨1, ?_⟩
    filter_upwards [ev_const_le_L (k := k) (max B 0)] with C hC p _
    have hc : (fr4 (k := k) J s).cost C 3 = 1 := rfl
    rw [hc, one_pow, one_mul, Wt_one, zpow_zero, mul_one, pow_one]
    refine le_trans ?_ hC
    by_cases hθ : p 3 ∈ Icc (-R : ℝ) R
    · exact (hB _ hθ).trans (le_max_left _ _)
    · have h3 : R < |p 3| := by
        by_contra h
        rw [not_lt, abs_le] at h
        exact hθ h
      have ho : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
      have e : ⇑f =ᶠ[𝓝 (p 3)] ⇑(const 0 : SF ℝ ℝ) := by
        filter_upwards [ho.mem_nhds h3] with y hy using h y hy
      have : itd n (const 0 : SF ℝ ℝ) (p 3) = 0 := by
        cases n with
        | zero => rfl
        | succ n => rw [itd_const_succ]; rfl
      rw [(itd_congr e n).eq_of_nhds, this, norm_zero]; exact le_max_right _ _
  exact h1.ofReal

theorem isO_k4 {J : Config k → Set ℝ} {s : ℕ} : IsO (fr4 J s) (fun _ => k4) (Wt 0 one1) :=
  isO_fixed (f := cut 3 4) (R := 4) fun _ h => cut_eq_zero (by norm_num) (by norm_num) h.le
theorem isO_uloc {J : Config k → Set ℝ} {s : ℕ} : IsO (fr4 J s) (fun _ => uloc) (Wt 0 one1) :=
  isO_fixed (f := U0 * cut 4 5) (R := 5) fun θ h => by
    change U0 θ * cut 4 5 θ = 0
    rw [cut_eq_zero (by norm_num) (by norm_num) h.le, mul_zero]
theorem isO_wloc {J : Config k → Set ℝ} {s : ℕ} : IsO (fr4 J s) (fun _ => wloc) (Wt 0 one1) :=
  isO_fixed (f := d1 W0) (R := 3) fun _ h => d1_W0_zero (Or.inr h.le)
theorem isO_tloc {J : Config k → Set ℝ} {s : ℕ} : IsO (fr4 J s) (fun _ => tloc) (Wt 0 one1) :=
  isO_fixed (f := idt * cut 3 4) (R := 4) fun θ h => by
    change θ * cut 3 4 θ = 0
    rw [cut_eq_zero (by norm_num) (by norm_num) h.le, mul_zero]

end Base

end MHD
