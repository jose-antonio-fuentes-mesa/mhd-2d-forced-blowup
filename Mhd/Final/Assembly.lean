/-
Section 9.8 of the paper: the end of the proof of the one-step proposition.
-/
import Mhd.Final.SymL
import Mhd.Background.ConfigExists

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem ofReal_lap (a : SF3 ℝ) : (ofReal (lap a) : SF3 ℂ) = lap (ofReal a) := by
  simp only [lap, map_add, pd_ofReal]
theorem ofReal_br (a b : SF3 ℝ) : (ofReal (br a b) : SF3 ℂ) = br (ofReal a) (ofReal b) := by
  simp only [br, map_sub, map_mul, pd_ofReal]
theorem ofReal_FF (a b : SF3 ℝ) : (ofReal (FF a b) : SF3 ℂ) = FF (ofReal a) (ofReal b) := by
  simp only [FF, map_add, map_sub, ofReal_br, ofReal_lap, ← pd_ofReal]
theorem ofReal_GG (a b : SF3 ℝ) : (ofReal (GG a b) : SF3 ℂ) = GG (ofReal a) (ofReal b) := by
  simp only [GG, map_add, ofReal_br, ← pd_ofReal]

theorem abs_eq_norm (F : SF3 ℝ) (w : List (Fin 3)) (p : Pt 3) :
    |pdw w F p| = ‖pdw w (ofReal F : SF3 ℂ) p‖ := by
  rw [pdw_ofReal]
  change _ = ‖((pdw w F p : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs]

namespace LayerData

variable (D : LayerData k)

/-- The set that contains the supports is a subset of the core of the pump. -/
theorem Ks_sub (C : Config k) : Ks C ⊆ {p | C.t₀ < p 0 ∧ InBall (1 / (4 * C.L)) p} := by
  intro p hp
  have hL := C.L_pos
  have h1 : C.t₀ < C.τ 0 := by linarith [C.t0_lt_ta, C.ta_lt_τ0, C.invL_pos]
  refine ⟨h1.trans_le hp.1, ?_⟩
  change p 1 ^ 2 + p 2 ^ 2 ≤ (1 / (4 * C.L)) ^ 2
  have e : (1 / (4 * C.L)) ^ 2 = 4 * (1 / (8 * C.L)) ^ 2 := by field_simp; norm_num
  have h2 := sq_le_sq' (abs_le.1 hp.2.1).1 (abs_le.1 hp.2.1).2
  have h3 := sq_le_sq' (abs_le.1 hp.2.2).1 (abs_le.1 hp.2.2).2
  have h4 : 0 ≤ (1 / (8 * C.L)) ^ 2 := sq_nonneg _
  rw [e]; linarith

theorem supp_re {C : Config k} {F : SF3 ℂ} (h : ∀ p, F p ≠ 0 → p ∈ Ks C) :
    tsupport (⇑(SF.re F)) ⊆ {p | C.t₀ < p 0 ∧ InBall (1 / (4 * C.L)) p} := by
  have h1 : Function.support (⇑(SF.re F)) ⊆ Ks C := fun p hp => h p fun h0 => hp (by
    change (F p).re = 0
    rw [h0]; rfl)
  exact (closure_minimal h1 (isClosed_Ks C)).trans (Ks_sub C)

theorem abs_le_of_ball {ρ : ℝ} (hρ : 0 ≤ ρ) {p : Pt 3} (h : InBall ρ p) : |p 1| ≤ ρ ∧ |p 2| ≤ ρ := by
  have h' : p 1 ^ 2 + p 2 ^ 2 ≤ ρ ^ 2 := h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 2)]) hρ, abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) hρ⟩

/-- **The new layer has all the properties of Proposition 2.3.** -/
theorem isLayer (hk : 1 ≤ k) : ∀ᶠ C in ev k, IsLayer k (1 / (qq k : ℝ)) (Asz k) C.L C.lam C.t₀ C.t₁ C.φ C.ψ
    (C.tf - 2 / C.gr) (C.tf - 1 / C.gr) (SF.re (D.phif C)) (SF.re (D.psif C)) := by
  filter_upwards [ev_gr (k := k), D.supp_layer, D.sym_layer, D.forces_final, D.size_phif hk, D.size_psif hk,
    D.core_final, D.rotates, D.current] with C hg hs hsym hf hb hb' hc hr hd
  have hgr := C.gr_pos
  have hi : 0 < 1 / C.gr := by positivity
  have e2 : 2 / C.gr = 2 * (1 / C.gr) := by ring
  have e4 : 4 / C.gr = 4 * (1 / C.gr) := by ring
  have hL := C.L_pos
  have hΛ := C.Λ_pos
  have hl := inv_pos.2 C.lam_pos
  have e5 : C.tf = C.tB + C.del := rfl
  obtain ⟨g1, g2, -⟩ := hg
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hsym
  have r1 : (ofReal (SF.re (D.phif C)) : SF3 ℂ) = D.phif C := ofReal_re_of_conj s1
  have r2 : (ofReal (SF.re (D.psif C)) : SF3 ℂ) = D.psif C := ofReal_re_of_conj s3
  have hτ : C.t₀ < C.tB := by
    linarith [C.t0_lt_ta, C.ta_lt_τ0, C.invL_pos, (tOn_lt C).1, (tOn_lt C).2.2]
  refine ⟨by linarith, by linarith, ?_, by linarith, supp_re hs.1, supp_re hs.2, fun t x y => ?_, fun t x y => ?_,
    fun w hw p hp => ?_, fun w hw p _ => ?_, fun w hw hw2 p _ => ?_, fun p hp hB => ?_, ⟨C.Γ, ?_, fun p hp hB => ?_⟩,
    ⟨C.Γ, hr⟩, hd⟩
  · linarith [C.tf_lt_tb, C.tb_lt_t1]
  · -- `φ̃` is even
    have h := congrArg (fun F : SF3 ℂ => F ![t, x, y]) s2
    change rfl3 (D.phif C) ![t, x, y] = _ at h
    rw [rfl3_vec] at h
    exact congrArg Complex.re h
  · -- `ψ̃` is odd
    have h := congrArg (fun F : SF3 ℂ => F ![t, x, y]) s4
    change rfl3 (D.psif C) ![t, x, y] = -(D.psif C ![t, x, y]) at h
    rw [rfl3_vec] at h
    have h2 := congrArg Complex.re h
    rw [Complex.neg_re] at h2; exact h2
  · -- (a)
    obtain ⟨h1, h2⟩ := hf w hw p hp
    rw [abs_eq_norm, abs_eq_norm, map_sub, map_sub, ofReal_FF, ofReal_FF, ofReal_GG, ofReal_GG, map_add, map_add, r1, r2]
    have h3 : 4 * C.Λ⁻¹ ≤ C.L⁻¹ := by
      have h4 := inv_anti₀ (by positivity) C.Λ_big
      rw [mul_inv] at h4
      have := inv_pos.2 hL
      linarith
    linarith
  · -- (b)
    rw [abs_eq_norm, r1]; exact hb w hw p
  · rw [abs_eq_norm, r2]; exact hb' w hw hw2 p
  · -- (c)
    rw [one_div] at hB
    obtain ⟨b1, b2⟩ := abs_le_of_ball hl.le hB
    change (D.psif C p).re = 0
    rw [(hc p hp b1 b2).2]; rfl
  · have h7 : C.Λ ≤ C.Γ := by rw [C.Γ_eq, ← C.pw_eq]; exact Λ_le_pw C (by norm_num)
    linarith [C.Λ_big]
  · rw [one_div] at hB
    obtain ⟨b1, b2⟩ := abs_le_of_ball hl.le hB
    have h := congrArg Complex.re (hc p hp b1 b2).1
    rw [Complex.ofReal_re] at h
    rw [← h]
    have h8 : ∀ (l : Fin 3) (F : SF3 ℂ), pd l (SF.re F) = SF.re (pd l F) := fun l F => D_re _ _
    rw [lap, h8, h8, h8, h8]; rfl

end LayerData

/-- **Proposition 2.3**, for all the configurations. -/
theorem oneStep_of_config (hk : 1 ≤ k) : OneStep k := by
  obtain ⟨D⟩ := exists_layerData k
  obtain ⟨Q', hQ'⟩ := mem_ev.1 (D.isLayer hk)
  have hq := qq_ge k
  have hq0 : (0 : ℝ) < qq k := by exact_mod_cast (by omega : 0 < qq k)
  set Q₁ := max Q' (max 20 k) with hQ₁
  have h1 : Q' ≤ Q₁ := le_max_left _ _
  have h2 : 20 ≤ Q₁ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : k ≤ Q₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨qq k * Q₁, 1 / (qq k : ℝ), ?_, by positivity, ?_, fun c hc0 hc1 => ?_⟩
  · calc k ≤ Q₁ := h3
      _ = 1 * Q₁ := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [div_le_one hq0]; exact_mod_cast (by omega : 1 ≤ qq k)
  obtain ⟨m, L₀, hL₀⟩ := hQ' Q₁ h1 c hc0 hc1
  refine ⟨4 * NN k Q₁ c + 6, max (max 2 L₀) (Real.exp (NN k Q₁ c + 1)), m, Asz k, by positivity,
    (le_max_left _ _).trans (le_max_left _ _), fun L t₀ t₁ φ ψ hL hp => ?_⟩
  have l1 : 2 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : L₀ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 : Real.exp (NN k Q₁ c + 1) ≤ L := (le_max_right _ _).trans hL
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_config h2 hc0 hc1 l1 l3 hp
  have key := hL₀ C c1 c2 (by rw [c4]) (by rw [c3]; exact l2)
  have e : C.lam = L ^ (qq k * Q₁) := by
    rw [C.lam_eq, C.Λ_eq, c1, c3, ← pow_mul, mul_comm]
  change IsLayer k _ _ C.L C.lam C.t₀ C.t₁ C.φ C.ψ _ _ _ _ at key
  rw [e, c3, c5, c6, c7, c8] at key
  exact ⟨_, _, _, _, key⟩

end MHD
