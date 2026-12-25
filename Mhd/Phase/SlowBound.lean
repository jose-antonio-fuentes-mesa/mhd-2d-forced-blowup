/-
Lemma 5.3 of the paper, second part: the operator `𝓢` is `O(1)` for weights that depend only on time.
-/
import Mhd.Phase.SlowPoisson

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {s : ℕ} {J : Config k → Set ℝ} {ς : Weight k 4} {a : ℤ}

/-- Weights that depend only on the time. -/
def TimeW (ς : Weight k 4) : Prop := ∀ C p p', p 0 = p' 0 → ς C p = ς C p'

theorem TimeW.thInd (h : TimeW ς) : ThInd ς := fun C p x =>
  h C _ _ (by rw [Function.update_of_ne (by decide)])

theorem timeW_one : TimeW (one1 : Weight k 4) := fun _ _ _ _ => rfl

/-- The cut-off functions are `O(1)`. -/
theorem isO_cutz (r R : ℝ) :
    IsO (fr4 J s) (fun _ => cutz r R) (Wt 0 one1) := by
  have hb : ∀ j : ℕ, ∃ B : ℝ, ∀ x : ℝ, |x| ≤ 4 → ‖((fun h : SF ℝ ℝ => d1 h)^[j] (cut r R)) x‖ ≤ B := by
    intro j
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
      ((fun h : SF ℝ ℝ => d1 h)^[j] (cut r R)).continuous.continuousOn
    exact ⟨B, fun x hx => hB x (abs_le.1 hx)⟩
  have h1 : ∀ i : Fin 4, i = 1 ∨ i = 2 →
      IsO (fr4 J s) (fun _ => (lift i (cut r R) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
    intro i hi
    refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun j => ?_
    obtain ⟨B, hB⟩ := hb j
    refine ⟨1, ?_⟩
    filter_upwards [ev_const_le_L B] with C hC p hp
    have hc : (fr4 J s).cost C i = 1 := by rcases hi with rfl | rfl <;> rfl
    have hx : |p i| ≤ 4 := by
      rcases hi with rfl | rfl
      · exact hp.2.1.le
      · exact hp.2.2.le
    rw [hc, one_pow, one_mul, pow_one, Wt_one, zpow_zero, mul_one]
    exact (hB _ hx).trans hC
  exact (h1 1 (Or.inl rfl)).coef_mul (h1 2 (Or.inr rfl)) (by norm_num)

theorem isO_chi1 : IsO (fr4 J s) (fun _ => chi1) (Wt 0 one1) := isO_cutz _ _
theorem isO_chi2 : IsO (fr4 J s) (fun _ => chi2) (Wt 0 one1) := isO_cutz _ _

/-- The coefficients (4.4), on smaller intervals of time. -/
theorem isO_psi' (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (i j : Fin 2) :
    IsO (fr4 J s) (fun C => C.psi i j) (Wt 0 one1) := (isO_psi (s := s) i j).mono_J hJ le_rfl
theorem isO_psii' (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (i j : Fin 2) :
    IsO (fr4 J s) (fun C => C.psii i j) (Wt 0 one1) := (isO_psii (s := s) i j).mono_J hJ le_rfl
theorem isO_pd0_psi' (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (i j : Fin 2) :
    IsO (fr4 J s) (fun C => pd 0 (C.psi i j)) (Wt 0 one1) := (isO_pd0_psi (s := s) i j).mono_J hJ le_rfl
theorem isO_pd0_psii' (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (i j : Fin 2) :
    IsO (fr4 J s) (fun C => pd 0 (C.psii i j)) (Wt 0 one1) := (isO_pd0_psii (s := s) i j).mono_J hJ le_rfl

theorem isO_z1 : IsO (fr4 J s) (fun _ : Config k => (X 1 : SF (Pt 4) ℝ)) (Wt 0 one1) := isO_z (Or.inl rfl)
theorem isO_z2 : IsO (fr4 J s) (fun _ : Config k => (X 2 : SF (Pt 4) ℝ)) (Wt 0 one1) := isO_z (Or.inr rfl)

theorem isO_wt (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (b : Fin 2) :
    IsO (fr4 J s) (fun C => C.wt b) (Wt 0 one1) := by
  have h := fun i : Fin 2 => ((isO_psi' (s := s) hJ i 0).coef_mul isO_z1 (d := 0) (by norm_num)).add
    ((isO_psi' (s := s) hJ i 1).coef_mul isO_z2 (d := 0) (by norm_num))
  exact ((isO_pd0_psii' hJ b 0).coef_mul (h 0) (by norm_num)).add
    ((isO_pd0_psii' hJ b 1).coef_mul (h 1) (by norm_num))

theorem isO_wt' (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (b : Fin 2) :
    IsO (fr4 J s) (fun C => C.wt' b) (Wt 0 one1) := by
  have h := fun i : Fin 2 => ((isO_pd0_psi' (s := s) hJ i 0).coef_mul isO_z1 (d := 0) (by norm_num)).add
    ((isO_pd0_psi' (s := s) hJ i 1).coef_mul isO_z2 (d := 0) (by norm_num))
  exact ((isO_psii' hJ b 0).coef_mul (h 0) (by norm_num)).add
    ((isO_psii' hJ b 1).coef_mul (h 1) (by norm_num))

/-- The bound of `𝓢₀[ξ]` in terms of the maximum of `ξ` at the same time. -/
theorem norm_S0_le (C : Config k) {ξ : SF (Pt 4) 𝕜} (h : SupZ 1 ξ) {p : Pt 4} (h1 : |p 1| ≤ 4)
    (h2 : |p 2| ≤ 4) {B : ℝ} (hB : ∀ x y, ‖ξ ![p 0, x, y, 0]‖ ≤ B) :
    ‖C.S0 ξ p‖ ≤ (knewt + (20 * C.L) ^ 3) * B := by
  have hL := C.hL
  have L0 := C.L_pos
  have hx : ∀ i : Fin 2, |C.Ψ i 0 (p 0) * p 1 + C.Ψ i 1 (p 0) * p 2| ≤ 8 * C.L := by
    intro i
    have b1 := C.lin.bound (p 0) i 0
    have b2 := C.lin.bound (p 0) i 1
    calc _ ≤ |C.Ψ i 0 (p 0) * p 1| + |C.Ψ i 1 (p 0) * p 2| := abs_add_le _ _
      _ ≤ C.L * 4 + C.L * 4 := by rw [abs_mul, abs_mul]; gcongr
      _ = _ := by ring
  have e : (fun i => C.gs i p) = ![p 0, C.Ψ 0 0 (p 0) * p 1 + C.Ψ 0 1 (p 0) * p 2,
      C.Ψ 1 0 (p 0) * p 1 + C.Ψ 1 1 (p 0) * p 2] := by ext i; fin_cases i <;> rfl
  rw [Config.S0, subst_apply, e]
  refine (norm_newt_le (Config.supX_gi h) (R' := 8 * C.L) (B := B) (by linarith) (by linarith)
    (hx 0) (hx 1) fun x' y' => ?_).trans (le_of_eq (by ring))
  rw [subst_apply]
  have e2 : (fun i => C.gi i ![p 0, x', y']) = ![p 0, C.psiiT 0 0 (p 0) * x' + C.psiiT 0 1 (p 0) * y',
      C.psiiT 1 0 (p 0) * x' + C.psiiT 1 1 (p 0) * y', 0] := by ext i; fin_cases i <;> rfl
  rw [e2]; exact hB _ _

theorem bd_S0 {ξ : Fam k 4 𝕜} (h : Bd (fr4 J s) [] ξ (Wt a ς)) (hς : TimeW ς)
    (hsupp : ∀ C, SupZ 1 (ξ C)) : Bd (fr4 J s) [] (fun C => C.S0 (ξ C)) (Wt a ς) := by
  have h0 := h.nonneg
  obtain ⟨N, hN⟩ := bd_nil_iff.1 h
  refine bd_nil_iff.2 ⟨N + 17, ?_⟩
  filter_upwards [hN, h0, ev_const_le_L knewt, ev_const_le_L 2] with C hC h0 hk hL2 p hp
  have L0 := C.L_pos
  have hw := h0 p hp
  have hB : ∀ x y, ‖ξ C ![p 0, x, y, 0]‖ ≤ C.L ^ N * Wt a ς C p := by
    intro x y
    by_cases hxy : 1 < |x| ∨ 1 < |y|
    · rw [hsupp C _ _ _ _ hxy, norm_zero]; positivity
    · rw [not_or, not_lt, not_lt] at hxy
      have h3 := hC ![p 0, x, y, 0] ⟨hp.1, by
        change |x| < 4 ∧ |y| < 4
        constructor <;> linarith [hxy.1, hxy.2]⟩
      have h5 : ς C ![p 0, x, y, 0] = ς C p := hς C _ _ rfl
      have h4 : Wt a ς C ![p 0, x, y, 0] = Wt a ς C p := by rw [Wt, Wt, h5]
      rwa [h4] at h3
  refine (norm_S0_le C (hsupp C) hp.2.1.le hp.2.2.le hB).trans ?_
  have h5 : knewt + (20 * C.L) ^ 3 ≤ C.L ^ 17 := by
    have h6 : (2 : ℝ) ^ 14 ≤ C.L ^ 14 := by gcongr
    have h7 : 0 ≤ C.L ^ 3 := by positivity
    have h8 : C.L ≤ C.L ^ 3 := by nlinarith [mul_pos L0 L0]
    calc knewt + (20 * C.L) ^ 3 ≤ C.L ^ 3 + 8000 * C.L ^ 3 := by nlinarith
      _ ≤ 2 ^ 14 * C.L ^ 3 := by nlinarith
      _ ≤ C.L ^ 14 * C.L ^ 3 := by gcongr
      _ = C.L ^ 17 := by ring
  calc _ ≤ C.L ^ 17 * (C.L ^ N * Wt a ς C p) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **Lemma 5.3:** the operator `𝓢₀` is `O(1)` for weights that depend only on `t`. -/
theorem IsO.S0 (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) {ξ : Fam k 4 𝕜} (h : IsO (fr4 J s) ξ (Wt a ς))
    (hς : TimeW ς) (hsupp : ∀ C, SupZ 1 (ξ C)) :
    IsO (fr4 J s) (fun C => C.S0 (ξ C)) (Wt a ς) := by
  refine isO_iff_forall_isOn.2 fun m => ?_
  induction m generalizing ξ a with
  | zero => exact isOn_zero (bd_S0 (h []) hς hsupp)
  | succ m ih =>
    refine IsOn.succ (bd_S0 (h []) hς hsupp) fun i => ?_
    have hz : ∀ b : Fin 2, IsOn (fr4 J s) m (fun C => C.S0 (SF.pd (zi b) (ξ C))) (Wt a ς) := fun b =>
      ih (h.pdz (zi_ne_zero b)) fun C => (hsupp C).pd _
    have hzi : ∀ b : Fin 2, IsOn (fr4 J s) m (fun C => SF.pd (zi b) (C.S0 (ξ C)))
        (fun C p => (fr4 J s).cost C (zi b) * Wt a ς C p) := by
      intro b
      refine ((hz b).mono (.of_le ?_)).congr' fun C => (Config.pdz_S0 (hsupp C) b).symm
      filter_upwards [h.nonneg] with C h0 p hp
      exact le_mul_of_one_le_left (h0 p hp) (fr4_one_le_cost C _)
    have hcases : i = 0 ∨ i = 3 ∨ i = zi 0 ∨ i = zi 1 := by fin_cases i <;> simp [zi]
    rcases hcases with rfl | rfl | rfl | rfl
    · -- the derivative in time
      have hn := h.wt_nonneg
      have k1 : IsO (fr4 J s) (fun C => SF.pd 0 (ξ C) + SF.ofReal (C.wt 0) * SF.pd 1 (ξ C) +
          SF.ofReal (C.wt 1) * SF.pd 2 (ξ C)) (Wt (a + s) ς) :=
        ((h.pd0 le_rfl).add (((isO_wt hJ 0).ofReal).coef_mul (h.pdz (by decide)) (by linarith))).add
          (((isO_wt hJ 1).ofReal).coef_mul (h.pdz (by decide)) (by linarith))
      have k2 := ih k1 fun C => (((hsupp C).pd 0).add (((hsupp C).pd 1).mul_left _)).add
        (((hsupp C).pd 2).mul_left _)
      have k3 : ∀ b : Fin 2, IsOn (fr4 J s) m (fun C => SF.ofReal (C.wt' b) *
          C.S0 (SF.pd (zi b) (ξ C))) (Wt (a + s) ς) := by
        intro b
        have h5 := (((isO_wt' (s := s) hJ b).ofReal (𝕜 := 𝕜)).isOn m).mul (hz b)
        refine h5.mono (.of_le ?_)
        filter_upwards [hn] with C h0 p hp
        rw [Wt_one, zpow_zero, one_mul, Wt, Wt]
        exact mul_le_mul_of_nonneg_right (Λz_le C (by linarith)) (h0 p hp)
      refine (((k2.add (k3 0)).add (k3 1)).mono (.of_le (Eventually.of_forall fun C p _ =>
        le_of_eq ?_))).congr' fun C => (Config.pd0_S0 (hsupp C)).symm
      rw [fr4_cost_zero, Wt, Wt, Λz_add, zpow_natCast]; ring
    · refine IsOn.congr' (F := fun _ => 0) ((isO_zero ?_).isOn m) fun C => (Config.slow_S0 (ξ C)).symm
      filter_upwards [h.nonneg] with C h0 p hp
      exact mul_nonneg ((fr4 J s).cost_pos C _).le (h0 p hp)
    · exact hzi 0
    · exact hzi 1

/-- The operator `𝓢` is `O(1)` for weights that depend only on `t`. -/
theorem IsO.Sl (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) {ξ : Fam k 4 𝕜} (h : IsO (fr4 J s) ξ (Wt a ς))
    (hς : TimeW ς) (hsupp : ∀ C, SupZ 1 (ξ C)) :
    IsO (fr4 J s) (fun C => C.Sl (ξ C)) (Wt a ς) :=
  (isO_chi2.ofReal).coef_mul (h.S0 hJ hς hsupp) (by linarith)

namespace Config

variable {C : Config k} {R : ℝ} {ξ η : SF (Pt 4) 𝕜}

theorem slow_Sl (ξ : SF (Pt 4) 𝕜) : Slow (C.Sl ξ) := by
  refine Slow.mul ?_ (slow_S0 ξ)
  rw [Slow, pd_ofReal, show pd 3 chi2 = 0 from slow_cutz 2 3, map_zero]

theorem supZ_Sl (ξ : SF (Pt 4) 𝕜) : SupZ 3 (C.Sl ξ) := (supZ_chi2.ofReal).mul_right _

theorem Sl_add (h : SupZ R ξ) (h' : SupZ R η) : C.Sl (ξ + η) = C.Sl ξ + C.Sl η := by
  rw [Sl, S0_add h h', mul_add]; rfl

theorem Sl_const_mul (h : SupZ R ξ) (c : 𝕜) : C.Sl (const c * ξ) = const c * C.Sl ξ := by
  rw [Sl, S0_const_mul h, Sl]; ring

theorem Sl_conj (h : SupZ R ξ) : C.Sl (SF.conj ξ) = SF.conj (C.Sl ξ) := by
  rw [Sl, S0_conj h, Sl, map_mul, conj_ofReal]

/-- If `ξ` is even in `z`, so is `𝓢[ξ]`. -/
theorem Sl_rfl4 (h : SupZ R ξ) : C.Sl (MHD.rfl4 ξ) = MHD.rfl4 (C.Sl ξ) := by
  rw [Sl, S0_rfl4 h, Sl, map_mul, rfl4_ofReal, chi2, rfl4_cutz]

/-- **Lemma 5.3:** `G^{ab} ∂_a ∂_b 𝓢[ξ] = ξ` where `|z₁|, |z₂| < 2`. -/
theorem slap_Sl (h : SupZ R ξ) (hs : Slow ξ) {p : Pt 4} (h1 : |p 1| < 2) (h2 : |p 2| < 2) :
    ⇑(C.slap (C.Sl ξ)) =ᶠ[𝓝 p] ⇑ξ := by
  have ho : IsOpen {q : Pt 4 | |q 1| < 2 ∧ |q 2| < 2} :=
    (isOpen_lt (continuous_apply 1).abs continuous_const).inter
      (isOpen_lt (continuous_apply 2).abs continuous_const)
  have h3 : ∀ q ∈ {q : Pt 4 | |q 1| < 2 ∧ |q 2| < 2}, ⇑(C.Sl ξ) =ᶠ[𝓝 q] ⇑(C.S0 ξ) := by
    intro q hq
    filter_upwards [ho.mem_nhds hq] with q' hq'
    change ((chi2 q' : ℝ) : 𝕜) * C.S0 ξ q' = C.S0 ξ q'
    rw [chi2_eq_one hq'.1.le hq'.2.le, RCLike.ofReal_one, one_mul]
  filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with q hq
  have h4 := fun i j => (D_congr_of_eventuallyEq (D_congr_of_eventuallyEq (h3 q hq) (Pi.single j 1))
    (Pi.single i 1)).eq_of_nhds
  have h5 : C.slap (C.Sl ξ) q = C.slap (C.S0 ξ) q := by
    have h4' : ∀ i j : Fin 4, pd i (pd j (C.Sl ξ)) q = pd i (pd j (C.S0 ξ)) q := h4
    simp only [slap, coe_add, coe_mul, Pi.add_apply, Pi.mul_apply, h4']
  rw [h5, slap_S0 h hs]

end Config

end MHD
