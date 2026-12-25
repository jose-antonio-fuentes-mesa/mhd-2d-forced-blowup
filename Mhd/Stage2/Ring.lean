/-
Section 8.2 of the paper: functions supported in the rings `2 ≤ dist(θ, Pℤ) ≤ 3`, and functions which are
negligible in the far region `dist(θ, Pℤ) ≥ L - 1`.
-/
import Mhd.Stage2.PerInv

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### The weight on the line -/

/-- The weight `e^{-c₁|θ|}`. -/
def wl : Weight k 4 := fun _ p => Real.exp (-(c1 * |p 3|))

theorem perOK5 (C : Config k) {F : Prof} (h : SupT 5 F) : PerOK C.P F := by
  have hL := C.hL
  exact ⟨C.P_pos, 5, by rw [C.P_eq]; linarith, h⟩

section Classes

variable {s : ℕ} {J : Config k → Set ℝ} {b d : ℤ} {F G : Fam k 4 ℂ}

/-- A function supported in `|θ| ≤ 5` decays. -/
theorem IsO.line (h : IsO (fr4 J s) F (Wt b one1)) (hs : ∀ C, SupT 5 (F C)) :
    IsO (fr4 J s) F (Wt b wl) := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N + 1, ?_⟩
  filter_upwards [hN, ev_const_le_L (Real.exp (c1 * 5))] with C h1 h2 p hp
  have hw := (wcost_pos ((fr4 J s).cost_pos C) w).le
  have hz := Λz_pos C b
  have hL := pow_pos C.L_pos N
  have hE : 0 < wl C p := Real.exp_pos _
  by_cases hθ : |p 3| ≤ 5
  · have h3 : (1 : ℝ) ≤ C.L * wl C p := by
      have h4 : 1 ≤ Real.exp (c1 * 5) * wl C p := by
        rw [wl, ← Real.exp_add, Real.one_le_exp_iff]
        have := mul_le_mul_of_nonneg_left hθ c1_pos.le
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_right h2 hE.le)
    refine (h1 p hp).trans ?_
    rw [Wt_one, Wt, pow_succ]
    calc wcost ((fr4 J s).cost C) w * C.L ^ N * C.Λ ^ b
        = wcost ((fr4 J s).cost C) w * C.L ^ N * C.Λ ^ b * 1 := by ring
      _ ≤ wcost ((fr4 J s).cost C) w * C.L ^ N * C.Λ ^ b * (C.L * wl C p) := by gcongr
      _ = _ := by ring
  · obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [((hs C).pdw w) t x y θ (not_le.1 hθ), norm_zero, Wt]
    have := pow_pos C.L_pos (N + 1)
    positivity

/-- The periodic extension of a function supported in `|θ| ≤ 5`. -/
theorem IsO.per_wd (h : IsO (fr4 J s) F (Wt b one1)) (hs : ∀ C, SupT 5 (F C)) :
    IsO (fr4 J s) (fun C => MHD.per C.P (F C)) (Wt b wd) :=
  (h.line hs).per (Eventually.of_forall fun C => perOK5 C (hs C)) ⟨0, Eventually.of_forall fun C p _ => by
    rw [pow_zero, one_mul]; exact le_rfl⟩

theorem IsO.wd_one (h : IsO (fr4 J s) F (Wt b wd)) : IsO (fr4 J s) F (Wt b one1) := h.wt_mono wle_wd_one

theorem IsO.per_one (h : IsO (fr4 J s) F (Wt b one1)) (hs : ∀ C, SupT 5 (F C)) :
    IsO (fr4 J s) (fun C => MHD.per C.P (F C)) (Wt b one1) := (h.per_wd hs).wd_one

end Classes

/-! ### Algebra of the periodic extension -/

theorem per_add {P : ℝ} {F G : Prof} (h : PerOK P F) (h' : PerOK P G) :
    per P (F + G) = per P F + per P G := by
  ext p
  rw [per_apply (h.add h'), coe_add, coe_add, Pi.add_apply, Pi.add_apply, per_apply h, per_apply h']

theorem per_mul_per {P : ℝ} {F G : Prof} (hG : PerT P G) (h : PerOK P F) :
    G * per P F = per P (G * F) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have e : ∀ q, (G * F) q = G q * F q := fun _ => rfl
  have e' : ∀ q, (G * per P F) q = G q * per P F q := fun _ => rfl
  rw [e', per_vec h, per_vec (h.mul_left G), e]
  congr 1
  have h1 : ∀ n : ℤ, G ![t, x, y, θ + P * n] = G ![t, x, y, θ] := by
    have hs := perT_iff'.1 hG
    have hnat : ∀ (n : ℕ) (θ : ℝ), G ![t, x, y, θ + P * n] = G ![t, x, y, θ] := by
      intro n
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        have : θ + P * ((n + 1 : ℕ) : ℝ) = (θ + P * n) + P := by push_cast; ring
        rw [this, hs, ih]
    intro n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast hnat m θ
    · have := hnat m (θ + P * ((-(m : ℤ) : ℤ) : ℝ))
      rw [← this]; congr 2; push_cast; ring_nf
  have h2 := h1 (-round (θ / P))
  rw [redT, ← h2]
  congr 2; push_cast; ring_nf

theorem per_zero' {P : ℝ} (hP : 0 < P) : per P (0 : Prof) = 0 := by
  have h : PerOK P (0 : Prof) := ⟨hP, 0, by linarith, SupT.zero⟩
  ext p; rw [per_apply h]; rfl

theorem per_congr {P : ℝ} {F G : Prof} (h : F = G) : per P F = per P G := by rw [h]

theorem per_neg {P : ℝ} {F : Prof} (h : PerOK P F) : per P (-F) = -per P F := by
  have := per_mul_per (P := P) (G := const (-1)) (Slow.const _).perT h
  rw [map_neg, map_one, neg_one_mul, neg_one_mul] at this
  exact this.symm

theorem per_sub {P : ℝ} {F G : Prof} (h : PerOK P F) (h' : PerOK P G) :
    per P (F - G) = per P F - per P G := by
  have hn : PerOK P (-G) := by have := h'.mul_left (-1); rwa [neg_one_mul] at this
  rw [sub_eq_add_neg, per_add h hn, per_neg h', ← sub_eq_add_neg]

theorem per_conj {P : ℝ} {F : Prof} (h : PerOK P F) : per P (SF.conj F) = SF.conj (per P F) := by
  have h' : PerOK P (SF.conj F) := ⟨h.1, h.2.choose, h.2.choose_spec.1, fun t x y θ hθ => by
    rw [conj_apply, h.2.choose_spec.2 t x y θ hθ, map_zero]⟩
  ext p; rw [per_apply h', conj_apply, conj_apply, per_apply h]

/-! ### The far region -/

/-- A cut-off which is `1` if `dist(θ, Pℤ) ≥ L - 2` and `0` if `dist(θ, Pℤ) ≤ L - 3`. -/
def farc (C : Config k) : Prof := 1 - per C.P (rc (lift 3 (chic (C.L - 2))))

theorem supT_chic (L : ℝ) : SupT L (rc (lift 3 (chic L)) : Prof) := fun t x y θ h => by
  change ((chic L θ : ℝ) : ℂ) = 0
  rw [chic_zero h.le]; simp

theorem perOK_far (C : Config k) : PerOK C.P (rc (lift 3 (chic (C.L - 2))) : Prof) :=
  ⟨C.P_pos, C.L - 2, by rw [C.P_eq]; linarith [C.hL], supT_chic _⟩

theorem farc_zero (C : Config k) {p : Pt 4} (h : |redT C.P (p 3)| ≤ C.L - 3) : farc C p = 0 := by
  have : per C.P (rc (lift 3 (chic (C.L - 2)))) p = 1 := by
    rw [per_apply (perOK_far C)]
    change ((chic (C.L - 2) (redT C.P (p 3)) : ℝ) : ℂ) = 1
    rw [chic_one (by linarith)]; simp
  change 1 - _ = (0 : ℂ)
  rw [this, sub_self]

theorem farc_one (C : Config k) {p : Pt 4} (h : C.L - 2 ≤ |redT C.P (p 3)|) : farc C p = 1 := by
  have : per C.P (rc (lift 3 (chic (C.L - 2)))) p = 0 := by
    rw [per_apply (perOK_far C)]
    change ((chic (C.L - 2) (redT C.P (p 3)) : ℝ) : ℂ) = 0
    rw [chic_zero h]; simp
  change 1 - _ = (1 : ℂ)
  rw [this, sub_zero]

theorem perT_farc (C : Config k) : PerT C.P (farc C) := by
  have h1 : PerT C.P (1 : Prof) := by rw [← map_one const]; exact (Slow.const _).perT
  exact h1.sub (perT_per (perOK_far C))

/-- Continuity of the distance to `Pℤ`. -/
theorem redT_near {P : ℝ} (hP : 0 < P) (θ θ' : ℝ) : |redT P θ| ≤ |redT P θ'| + |θ - θ'| := by
  have h := abs_redT_le_abs hP θ (round (θ' / P))
  have e : θ - P * round (θ' / P) = redT P θ' + (θ - θ') := by rw [redT]; ring
  rw [e] at h
  exact h.trans (abs_add_le _ _)

/-- **Functions that decay are negligible in the far region.** -/
theorem far_negl {F : Fam k 4 ℂ} {b : ℤ} (h : IsO F2 F (Wt b wd)) : Negl (fun C => farc C * F C) := by
  -- the cut-off is `O(1)`, and its derivatives vanish near the rings
  have hf : IsO F2 (fun C : Config k => farc C) (Wt 0 one1) := by
    have h1 : IsO F2 (fun C : Config k => (lift 3 (chic (C.L - 2)) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
      refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun n => ?_
      obtain ⟨B, _, hB⟩ := exists_bound_chic n
      refine ⟨1, ?_⟩
      filter_upwards [ev_const_le_L (k := k) B] with C hC p _
      have hc : (F2 (k := k)).cost C 3 = 1 := rfl
      rw [hc, one_pow, one_mul, Wt_one, zpow_zero, mul_one, pow_one]
      exact (hB n le_rfl _ _).trans hC
    exact (isO_one.sub ((h1.ofReal).per' (Eventually.of_forall perOK_far) thInd_one)).congr' fun _ => rfl
  intro n w
  obtain ⟨N, hN⟩ := (hf.mul h) w
  have hc : 0 < c1 / 2 := half_pos c1_pos
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b - n ≤ m := ⟨(b - n).toNat, Int.self_le_toNat _⟩
  refine ⟨N, ?_⟩
  filter_upwards [hN, ev_exp_le hc m, ev_const_le_L 8] with C h1 h2 hL p hp
  have hw := (wcost_pos ((F2 (k := k)).cost_pos C) w).le
  have hLN := pow_pos C.L_pos N
  have hzn := Λz_pos C n
  by_cases hd : |redT C.P (p 3)| < C.L - 3
  · -- near the rings the product vanishes identically
    have ho : ⇑(farc C * F C) =ᶠ[𝓝 p] ⇑(0 : Prof) := by
      have hop : IsOpen {q : Pt 4 | |q 3 - p 3| < C.L - 3 - |redT C.P (p 3)|} :=
        isOpen_lt ((continuous_apply 3).sub continuous_const).abs continuous_const
      have hp0 : p ∈ {q : Pt 4 | |q 3 - p 3| < C.L - 3 - |redT C.P (p 3)|} := by
        have h0 : 0 < C.L - 3 - |redT C.P (p 3)| := sub_pos.2 hd
        rw [mem_ofPred_eq, sub_self, abs_zero]; exact h0
      filter_upwards [hop.mem_nhds hp0] with q hq
      have h3 := redT_near C.P_pos (q 3) (p 3)
      have hq' : |q 3 - p 3| < C.L - 3 - |redT C.P (p 3)| := hq
      rw [coe_mul, Pi.mul_apply, farc_zero C (by linarith), zero_mul]; rfl
    rw [(pdw_congr_of_eventuallyEq ho w).eq_of_nhds, pdw_zero]
    simp only [coe_zero, Pi.zero_apply, norm_zero, Wt_one]
    positivity
  · rw [not_lt] at hd
    refine (h1 p hp).trans ?_
    have h4 : wd C p ≤ (C.Λ ^ m)⁻¹ := by
      refine le_trans (Real.exp_le_exp.2 ?_) h2
      have := mul_le_mul_of_nonneg_left hd c1_pos.le
      have h5 : c1 * (C.L / 2) ≤ c1 * (C.L - 3) := by have := c1_pos; gcongr; linarith
      linarith
    have h6 : C.Λ ^ b * wd C p ≤ C.Λ ^ n := by
      calc C.Λ ^ b * wd C p ≤ C.Λ ^ b * (C.Λ ^ m)⁻¹ := by have := Λz_pos C b; gcongr
        _ = C.Λ ^ (b - m) := by rw [C.inv_pow_eq, ← Λz_add]; rfl
        _ ≤ C.Λ ^ n := Λz_le C (by linarith)
    have e : Wt 0 one1 C p * Wt b wd C p = C.Λ ^ b * wd C p := by rw [Wt_one, zpow_zero, one_mul, Wt]
    rw [e, Wt_one]
    gcongr

/-! ### The core -/

/-- The points of the core, for the wave components: `t ∈ (t_B, t_f)`, `|z₁|, |z₂| < 1/2`,
`|θ| < L - 1`. -/
def InK (C : Config k) (t x y θ : ℝ) : Prop :=
  t ∈ J2 C ∧ |x| < 1 / 2 ∧ |y| < 1 / 2 ∧ |θ| < C.L - 1

/-- `F` vanishes in the core, outside of the rings. -/
def VanK (C : Config k) (F : Prof) : Prop := ∀ t x y θ : ℝ, InK C t x y θ → (|θ| < 2 ∨ 3 < |θ|) →
  F ![t, x, y, θ] = 0

/-- The cut-off `1` for `|θ| ≤ 4`, `0` for `|θ| ≥ 5`. -/
def k5 : Prof := rc (lift 3 (cut 4 5))

theorem supT_k5 : SupT 5 k5 := fun t x y θ h => by
  change ((cut 4 5 θ : ℝ) : ℂ) = 0
  rw [cut_eq_zero (by norm_num) (by norm_num) h.le]; simp

theorem k5_one {t x y θ : ℝ} (h : |θ| ≤ 4) : k5 ![t, x, y, θ] = 1 := by
  change ((cut 4 5 θ : ℝ) : ℂ) = 1
  rw [cut_eq_one (by norm_num) (by norm_num) h]; simp

theorem isO_k5 {J : Config k → Set ℝ} {s : ℕ} : IsO (fr4 J s) (fun _ => k5) (Wt 0 one1) := by
  have h1 : IsO (fr4 J s) (fun _ : Config k => (lift 3 (cut 4 5) : SF (Pt 4) ℝ)) (Wt 0 one1) := by
    refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun n => ?_
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).exists_bound_of_continuousOn
      (itd n (cut 4 5)).continuous.continuousOn
    refine ⟨1, ?_⟩
    filter_upwards [ev_const_le_L (k := k) (max B 0)] with C hC p _
    have hc : (fr4 (k := k) J s).cost C 3 = 1 := rfl
    rw [hc, one_pow, one_mul, Wt_one, zpow_zero, mul_one, pow_one]
    refine le_trans ?_ hC
    by_cases hθ : p 3 ∈ Icc (-5 : ℝ) 5
    · exact (hB _ hθ).trans (le_max_left _ _)
    · have h3 : 5 < |p 3| := by
        by_contra h
        rw [not_lt, abs_le] at h
        exact hθ h
      have ho : IsOpen {y : ℝ | 5 < |y|} := isOpen_lt continuous_const continuous_abs
      have e : ⇑(cut 4 5) =ᶠ[𝓝 (p 3)] ⇑(const 0 : SF ℝ ℝ) := by
        filter_upwards [ho.mem_nhds h3] with y hy
        exact cut_eq_zero (by norm_num) (by norm_num) (le_of_lt hy)
      rw [(itd_congr e n).eq_of_nhds]
      have : itd n (const 0 : SF ℝ ℝ) (p 3) = 0 := by
        cases n with
        | zero => rfl
        | succ n => rw [itd_const_succ]; rfl
      rw [this, norm_zero]; exact le_max_right _ _
  exact h1.ofReal

/-- **Decomposition of a function that vanishes in the core outside of the rings.** -/
theorem near_far {C : Config k} (hL : 8 ≤ C.L) {F : Prof} (hp : PerT C.P F) (hz : SupZ (1 / 4) F)
    (hv : VanK C F) {q : Pt 4} (hq : q 0 ∈ J2 C) : F q - per C.P (k5 * F) q = (farc C * F) q := by
  have hok : PerOK C.P (k5 * F) := perOK5 C (supT_k5.mul_right F)
  have hP := C.P_pos
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  change t ∈ J2 C at hq
  -- reduce to the central period
  have hred : F ![t, x, y, θ] = F ![t, x, y, redT C.P θ] := by
    have h1 := per_mul_per hp (F := k5) (perOK5 C supT_k5)
    have h2 := perT_iff'.1 hp
    have hnat : ∀ (n : ℕ) (θ : ℝ), F ![t, x, y, θ + C.P * n] = F ![t, x, y, θ] := by
      intro n
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        have : θ + C.P * ((n + 1 : ℕ) : ℝ) = (θ + C.P * n) + C.P := by push_cast; ring
        rw [this, h2, ih]
    rw [redT]
    obtain ⟨m, hm⟩ := (round (θ / C.P)).eq_nat_or_neg
    rcases hm with hm | hm
    · rw [hm, ← hnat m (θ - C.P * ((m : ℤ) : ℝ))]; congr 2; push_cast; ring_nf
    · rw [hm, ← hnat m θ]; congr 2; push_cast; ring_nf
  have e1 : ∀ θ, (k5 * F) ![t, x, y, θ] = k5 ![t, x, y, θ] * F ![t, x, y, θ] := fun _ => rfl
  have e2 : (farc C * F) ![t, x, y, θ] = farc C ![t, x, y, θ] * F ![t, x, y, θ] := rfl
  rw [per_vec hok, e1, e2, hred]
  set θ' := redT C.P θ with hθ'
  have h3 : (![t, x, y, θ] : Pt 4) 3 = θ := rfl
  by_cases hxy : 1 / 4 < |x| ∨ 1 / 4 < |y|
  · rw [hz t x y θ' hxy]; ring
  · rw [not_or, not_lt, not_lt] at hxy
    rcases lt_or_ge |θ'| (C.L - 1) with h | h
    · by_cases hB : |θ'| < 2 ∨ 3 < |θ'|
      · rw [hv t x y θ' ⟨hq, by linarith [hxy.1], by linarith [hxy.2], h⟩ hB]; ring
      · rw [not_or, not_lt, not_lt] at hB
        rw [k5_one (by linarith [hB.2]), farc_zero C (by rw [h3, ← hθ']; linarith [hB.2])]; ring
    · have h5 : k5 ![t, x, y, θ'] = 0 := supT_k5 t x y θ' (by linarith)
      rw [h5, farc_one C (by rw [h3, ← hθ']; linarith)]; ring

/-- Functions `per s + (negligible)`, with `s` supported in the rings: the form of the residuals with
wavenumber different from zero. -/
def RingF (b : ℤ) (F : Fam k 4 ℂ) : Prop := ∃ s : Fam k 4 ℂ, (∀ C, SupT 5 (s C)) ∧ (∀ C, SupZ (1 / 4) (s C)) ∧
  (∀ᶠ C in ev k, VanK C (s C)) ∧ IsO F2 s (Wt b one1) ∧ Negl (fun C => F C - per C.P (s C))

/-- A decaying function which vanishes in the core outside of the rings is of this form. -/
theorem ringF_of {b : ℤ} {F : Fam k 4 ℂ} (h : IsO F2 F (Wt b wd)) (hp : ∀ C, PerT C.P (F C))
    (hz : ∀ C, SupZ (1 / 4) (F C)) (hv : ∀ᶠ C in ev k, VanK C (F C)) : RingF b F := by
  refine ⟨fun C => k5 * F C, fun C => supT_k5.mul_right _, fun C => (hz C).mul_left _, ?_,
    isO_k5.coef_mul h.wd_one (by linarith), ?_⟩
  · filter_upwards [hv] with C hv t x y θ hK hθ
    change _ * F C _ = 0
    rw [hv t x y θ hK hθ, mul_zero]
  · refine (far_negl h).congr ?_
    filter_upwards [ev_const_le_L (k := k) 8, hv] with C hL hv p hp'
    have ho : IsOpen {q : Pt 4 | q 0 ∈ J2 C} := isOpen_Ioo.preimage (continuous_apply 0)
    filter_upwards [ho.mem_nhds hp'.1] with q hq
    exact (near_far hL (hp C) (hz C) hv hq).symm

theorem VanK.add {C : Config k} {F G : Prof} (h : VanK C F) (h' : VanK C G) : VanK C (F + G) :=
  fun t x y θ hK hθ => by rw [coe_add, Pi.add_apply, h t x y θ hK hθ, h' t x y θ hK hθ, add_zero]
theorem VanK.mul_left {C : Config k} {F : Prof} (h : VanK C F) (G : Prof) : VanK C (G * F) :=
  fun t x y θ hK hθ => by rw [coe_mul, Pi.mul_apply, h t x y θ hK hθ, mul_zero]
theorem VanK.mul_right {C : Config k} {F : Prof} (h : VanK C F) (G : Prof) : VanK C (F * G) :=
  fun t x y θ hK hθ => by rw [coe_mul, Pi.mul_apply, h t x y θ hK hθ, zero_mul]
theorem VanK.zero {C : Config k} : VanK C 0 := fun _ _ _ _ _ _ => rfl

/-- The derivatives also vanish. -/
theorem VanK.pd {C : Config k} {F : Prof} (h : VanK C F) (i : Fin 4) : VanK C (pd i F) := by
  intro t x y θ hK hθ
  have o0 : IsOpen {q : Pt 4 | q 0 ∈ J2 C} := isOpen_Ioo.preimage (continuous_apply 0)
  have ol : ∀ (i : Fin 4) (r : ℝ), IsOpen {q : Pt 4 | |q i| < r} := fun i r =>
    isOpen_lt (continuous_apply i).abs continuous_const
  have og : IsOpen {q : Pt 4 | 3 < |q 3|} := isOpen_lt continuous_const (continuous_apply 3).abs
  have ho : IsOpen {q : Pt 4 | (q 0 ∈ J2 C ∧ |q 1| < 1 / 2 ∧ |q 2| < 1 / 2 ∧ |q 3| < C.L - 1) ∧
      (|q 3| < 2 ∨ 3 < |q 3|)} :=
    (o0.inter ((ol 1 _).inter ((ol 2 _).inter (ol 3 _)))).inter ((ol 3 2).union og)
  have h1 : ⇑F =ᶠ[𝓝 ![t, x, y, θ]] ⇑(0 : Prof) := by
    filter_upwards [ho.mem_nhds ⟨hK, hθ⟩] with q hq
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
    exact h t x y θ hq.1 hq.2
  have h2 := (D_congr_of_eventuallyEq h1 (Pi.single i 1)).eq_of_nhds
  rw [pd_eq, h2, map_zero]; rfl

section RingClosure

variable {b d : ℤ} {F G : Fam k 4 ℂ}

theorem RingF.up (h : RingF b F) (hbd : b ≤ d) : RingF d F := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s, h1, h2, h3, h4.up hbd, h5⟩

theorem RingF.add (h : RingF b F) (h' : RingF b G) : RingF b (fun C => F C + G C) := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨s', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨fun C => s C + s' C, fun C => (h1 C).add (h1' C), fun C => (h2 C).add (h2' C), ?_, h4.add h4',
    (h5.add h5').congr' fun C => ?_⟩
  · filter_upwards [h3, h3'] with C a b using a.add b
  · rw [per_add (perOK5 C (h1 C)) (perOK5 C (h1' C))]; ring

theorem RingF.negl (h : RingF b F) (hG : Negl G) : RingF b (fun C => F C + G C) := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s, h1, h2, h3, h4, (h5.add hG).congr' fun C => by ring⟩

theorem RingF.of_negl (hG : Negl G) : RingF b G :=
  ⟨fun _ => 0, fun _ => SupT.zero, fun _ => SupZ.zero, Eventually.of_forall fun _ => VanK.zero,
    isO_zero_wt one1_nonneg, hG.congr' fun C => by rw [per_zero' C.P_pos, sub_zero]⟩

theorem RingF.congr' (h : RingF b F) (e : ∀ C, F C = G C) : RingF b G := by rw [← funext e]; exact h

/-- Changes on the region of the second stage are irrelevant. -/
theorem RingF.congr (h : RingF b F) (e : ∀ᶠ C in ev k, ∀ p ∈ (F2 (k := k)).R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(G C)) :
    RingF b G := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  refine ⟨s, h1, h2, h3, h4, h5.congr ?_⟩
  filter_upwards [e] with C hC p hp
  filter_upwards [hC p hp] with q hq
  change F C q - _ = G C q - _
  rw [hq]

theorem RingF.sum {ι : Type*} {t : Finset ι} {F : ι → Fam k 4 ℂ} (h : ∀ i ∈ t, RingF b (F i)) :
    RingF b (fun C => ∑ i ∈ t, F i C) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using RingF.of_negl (k := k) (b := b) Negl.zero
  | insert i t hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr' fun C => ?_
    rw [Finset.sum_insert hi]

/-- Multiplication by a slow coefficient. -/
theorem RingF.slow_mul {G : Fam k 4 ℂ} (hG : IsO F2 G (Wt d one1)) (hs : ∀ C, Slow (G C)) {e : ℤ}
    (h : RingF b F) (hd : d + b ≤ e) : RingF e (fun C => G C * F C) := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun C => G C * s C, fun C => (h1 C).mul_left _, fun C => (h2 C).mul_left _, ?_,
    hG.coef_mul h4 hd, (h5.mul_left hG).congr' fun C => ?_⟩
  · filter_upwards [h3] with C a using a.mul_left _
  · rw [← per_mul_per (hs C).perT (perOK5 C (h1 C))]; ring

/-- A function of this form is `O(Λ^b)`. -/
theorem RingF.isO (h : RingF b F) : IsO F2 F (Wt b one1) := by
  obtain ⟨s, h1, _, _, h4, h5⟩ := h
  exact ((h4.per_one h1).add (h5 b)).congr' fun C => by ring

end RingClosure

end MHD
