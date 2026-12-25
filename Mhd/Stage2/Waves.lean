/-
Section 8.3 of the paper: the class of the components with `ℓ ≠ 0`, and the symmetries.
-/
import Mhd.Stage2.LinModel

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### Reflections -/

theorem SupT.rfl4 {R : ℝ} {F : Prof} (h : SupT R F) : SupT R (rfl4 F) := fun t x y θ hθ => by
  rw [rfl4_vec]; exact h _ _ _ _ (by rwa [abs_neg])
theorem SupT.conj {R : ℝ} {F : Prof} (h : SupT R F) : SupT R (SF.conj F) := fun t x y θ hθ => by
  rw [conj_apply, h _ _ _ _ hθ, map_zero]
theorem InK.refl {C : Config k} {t x y θ : ℝ} (h : InK C t x y θ) : InK C t (-x) (-y) (-θ) :=
  ⟨h.1, by rw [abs_neg]; exact h.2.1, by rw [abs_neg]; exact h.2.2.1, by rw [abs_neg]; exact h.2.2.2⟩
theorem VanK.rfl4 {C : Config k} {F : Prof} (h : VanK C F) : VanK C (rfl4 F) := fun t x y θ hK hθ => by
  rw [rfl4_vec]; exact h _ _ _ _ hK.refl (by rwa [abs_neg])
theorem VanC.rfl4 {C : Config k} {F : Prof} (h : VanC C F) : VanC C (rfl4 F) := fun t x y θ hK => by
  rw [rfl4_vec]; exact h _ _ _ _ hK.refl
theorem VanK.conj {C : Config k} {F : Prof} (h : VanK C F) : VanK C (SF.conj F) := fun t x y θ hK hθ => by
  rw [conj_apply, h _ _ _ _ hK hθ, map_zero]
theorem VanC.conj {C : Config k} {F : Prof} (h : VanC C F) : VanC C (SF.conj F) := fun t x y θ hK => by
  rw [conj_apply, h _ _ _ _ hK, map_zero]

theorem redT_neg {P θ : ℝ} (hP : 0 < P) (h : |redT P θ| < P / 2) : redT P (-θ) = -redT P θ := by
  have h1 := redT_add hP (-redT P θ) (-round (θ / P))
  have e : -redT P θ + P * ((-round (θ / P) : ℤ) : ℝ) = -θ := by rw [redT]; push_cast; ring
  rw [e] at h1
  rw [h1, redT_eq_self hP (by rwa [abs_neg])]

theorem per_rfl4 {C : Config k} {F : Prof} (hT : SupT 5 F) :
    MHD.per C.P (rfl4 F) = rfl4 (MHD.per C.P F) := by
  have hP := C.P_pos
  have hL := C.hL
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [per_vec (perOK5 C hT.rfl4), rfl4_vec, rfl4_vec, per_vec (perOK5 C hT)]
  by_cases h : |redT C.P θ| < C.P / 2
  · rw [redT_neg hP h]
  · have h1 : C.P / 2 ≤ |redT C.P θ| := not_lt.1 h
    have h5 : 5 < C.P / 2 := by rw [C.P_eq]; linarith
    have h2 : C.P / 2 ≤ |redT C.P (-θ)| := by
      by_contra h3
      rw [not_le] at h3
      have h4 := redT_neg hP h3
      rw [neg_neg] at h4
      rw [h4, abs_neg] at h1
      linarith
    rw [hT _ _ _ _ (by rw [abs_neg]; linarith), hT _ _ _ _ (by linarith)]

theorem one1_refl (C : Config k) (p : Pt 4) : (one1 : Weight k 4) C (Config.refl4 p) = one1 C p := rfl

section Classes

variable {b d e : ℤ} {F G : Fam k 4 ℂ}

theorem Negl.conj (h : Negl F) : Negl (fun C => SF.conj (F C)) := fun n => (h n).conj
theorem Negl.rfl4 (h : Negl F) : Negl (fun C => MHD.rfl4 (F C)) := fun n => (h n).rfl4 one1_refl

theorem RingF.conj (h : RingF b F) : RingF b (fun C => SF.conj (F C)) := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun C => SF.conj (s C), fun C => (h1 C).conj, fun C => (h2 C).conj, ?_, h4.conj,
    h5.conj.congr' fun C => ?_⟩
  · filter_upwards [h3] with C h using h.conj
  · rw [map_sub, per_conj (perOK5 C (h1 C))]

theorem RingF.rfl4 (h : RingF b F) : RingF b (fun C => MHD.rfl4 (F C)) := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun C => MHD.rfl4 (s C), fun C => (h1 C).rfl4, fun C => (h2 C).rfl4, ?_, h4.rfl4 one1_refl,
    h5.rfl4.congr' fun C => ?_⟩
  · filter_upwards [h3] with C h using h.rfl4
  · rw [map_sub, per_rfl4 (h1 C)]

/-- **The waves**: periodic functions, supported in the rings and in `|z₁|, |z₂| ≤ 1/4`. -/
def WaveF (e : ℤ) (F : Fam k 4 ℂ) : Prop := ∃ ζ : Fam k 4 ℂ, (∀ C, SupT 5 (ζ C)) ∧
  (∀ C, SupZ (1 / 4) (ζ C)) ∧ IsO F2 ζ (Wt e one1) ∧ (∀ᶠ C in ev k, VanK C (ζ C)) ∧
  ∀ C, F C = MHD.per C.P (ζ C)

theorem WaveF.wd (h : WaveF e F) : IsO F2 F (Wt e wd) := by
  obtain ⟨ζ, h1, _, h3, _, h5⟩ := h
  exact (h3.per_wd h1).congr' fun C => (h5 C).symm
theorem WaveF.isO (h : WaveF e F) : IsO F2 F (Wt e one1) := h.wd.wd_one
theorem WaveF.perT (h : WaveF e F) (C : Config k) : PerT C.P (F C) := by
  obtain ⟨ζ, h1, _, _, _, h5⟩ := h
  rw [h5]; exact perT_per (perOK5 C (h1 C))
theorem WaveF.supZ (h : WaveF e F) (C : Config k) : SupZ (1 / 4) (F C) := by
  obtain ⟨ζ, _, h2, _, _, h5⟩ := h
  rw [h5]; exact (h2 C).per _
theorem WaveF.vanK (h : WaveF e F) : ∀ᶠ C in ev k, VanK C (F C) := by
  obtain ⟨ζ, h1, _, _, h4, h5⟩ := h
  filter_upwards [h4] with C hC
  rw [h5]; exact hC.per (perOK5 C (h1 C))
theorem WaveF.up (h : WaveF e F) (hd : e ≤ d) : WaveF d F := by
  obtain ⟨ζ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ζ, h1, h2, h3.up hd, h4, h5⟩
theorem WaveF.zero : WaveF e (fun _ => 0 : Fam k 4 ℂ) :=
  ⟨fun _ => 0, fun _ => SupT.zero, fun _ => SupZ.zero, isO_zero_wt one1_nonneg,
    Eventually.of_forall fun _ => VanK.zero, fun C => (per_zero' C.P_pos).symm⟩
theorem WaveF.congr' (h : WaveF e F) (he : ∀ C, F C = G C) : WaveF e G := by rw [← funext he]; exact h
theorem WaveF.add (h : WaveF e F) (h' : WaveF e G) : WaveF e (fun C => F C + G C) := by
  obtain ⟨ζ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ζ', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨fun C => ζ C + ζ' C, fun C => (h1 C).add (h1' C), fun C => (h2 C).add (h2' C), h3.add h3', ?_,
    fun C => ?_⟩
  · filter_upwards [h4, h4'] with C a b using a.add b
  · change F C + G C = _
    rw [per_add (perOK5 C (h1 C)) (perOK5 C (h1' C)), h5, h5']
theorem WaveF.const_mul (h : WaveF e F) (c : ℂ) : WaveF e (fun C => const c * F C) := by
  obtain ⟨ζ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun C => const c * ζ C, fun C => (h1 C).mul_left _, fun C => (h2 C).mul_left _,
    (isO_numeral c).coef_mul h3 (by linarith), ?_, fun C => ?_⟩
  · filter_upwards [h4] with C a using a.mul_left _
  · change const c * F C = _
    rw [← per_mul_per (Slow.const _).perT (perOK5 C (h1 C)), h5]
theorem WaveF.conj (h : WaveF e F) : WaveF e (fun C => SF.conj (F C)) := by
  obtain ⟨ζ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun C => SF.conj (ζ C), fun C => (h1 C).conj, fun C => (h2 C).conj, h3.conj, ?_, fun C => ?_⟩
  · filter_upwards [h4] with C a using a.conj
  · change SF.conj (F C) = _
    rw [h5, per_conj (perOK5 C (h1 C))]
theorem WaveF.rfl4 (h : WaveF e F) : WaveF e (fun C => MHD.rfl4 (F C)) := by
  obtain ⟨ζ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun C => MHD.rfl4 (ζ C), fun C => (h1 C).rfl4, fun C => (h2 C).rfl4, h3.rfl4 one1_refl, ?_, fun C => ?_⟩
  · filter_upwards [h4] with C a using a.rfl4
  · change MHD.rfl4 (F C) = _
    rw [h5, per_rfl4 (h1 C)]

/-- **Products of a function that vanishes in the core and one which decays are negligible.** -/
theorem negl_core (hF : IsO F2 F (Wt d one1)) (hp : ∀ C, PerT C.P (F C)) (hv : ∀ᶠ C in ev k, VanC C (F C))
    (hG : IsO F2 G (Wt e wd)) (hz : ∀ C, SupZ (1 / 4) (G C)) : Negl (fun C => F C * G C) := by
  refine ((far_negl hG).mul_right hF).congr ?_
  filter_upwards [hv] with C h1 p hp'
  filter_upwards [(isOpen_J2 C).mem_nhds hp'.1] with q hq
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  have hq' : t ∈ J2 C := hq
  change farc C _ * G C _ * F C _ = F C _ * G C _
  by_cases hxy : 1 / 4 < |x| ∨ 1 / 4 < |y|
  · rw [hz C t x y θ hxy]; ring
  rw [not_or, not_lt, not_lt] at hxy
  by_cases h : |redT C.P θ| < C.L - 1
  · rw [(hp C).eval_redT, h1 t x y _ ⟨hq', by linarith [hxy.1], by linarith [hxy.2], h⟩]; ring
  · rw [farc_one C (p := ![t, x, y, θ]) (by
      change C.L - 2 ≤ |redT C.P θ|
      linarith [not_lt.1 h])]; ring

end Classes

/-! ### The symmetries of the linear operators -/

namespace Config

variable {C : Config k}

theorem trl_conj (i : ℕ × ℤ) (F : Prof) : C.trl (i.1, -i.2) (SF.conj F) = SF.conj (C.trl i F) := by
  have h : SF.conj (const (C.ik i.2) : Prof) = const (C.ik (-i.2)) := by rw [conj_const, ik_conj]
  have h2 : ∀ c : ℝ, SF.conj (const (c : ℂ) : Prof) = const (c : ℂ) := fun c => by
    rw [conj_const, Complex.conj_ofReal]
  rw [trl_eq, trl_eq, tr_conj, map_add, map_mul, map_add, map_mul, h, h2, conj_ofReal]

theorem trl_rfl4 (i : ℕ × ℤ) (F : Prof) : C.trl (i.1, -i.2) (rfl4 F) = rfl4 (C.trl i F) := by
  have h : ∀ c : ℂ, rfl4 (const c : Prof) = const c := fun _ => rfl
  have h2 : (const (C.ik (-i.2)) : Prof) = -const (C.ik i.2) := by
    rw [← map_neg]; congr 1; rw [ik, ik]; push_cast; ring
  have h3 : (SF.ofReal (-(const C.ν * C.ee 1)) : Prof) = -SF.ofReal (const C.ν * C.ee 1) := map_neg _ _
  rw [trl_eq, trl_eq, tr_rfl4, map_add, map_mul, map_add, map_mul, h, h, rfl4_ofReal, rfl4_ee1, h2, h3]
  ring

theorem LZl_conj {Zb : Prof} (h : SF.conj Zb = Zb) (hs : SupZ 1 Zb) (i : ℕ × ℤ) {ξ : Prof} {R : ℝ}
    (hξ : SupZ R ξ) : C.LZl Zb (i.1, -i.2) (SF.conj ξ) = SF.conj (C.LZl Zb i ξ) := by
  have h2 : ∀ c : ℝ, SF.conj (const (c : ℂ) : Prof) = const (c : ℂ) := fun c => by
    rw [conj_const, Complex.conj_ofReal]
  have hB : SF.conj (C.Bo Zb) = C.Bo Zb := by rw [← Bo_conj hs, h]
  have e1 : ∀ c, SF.conj (C.dd c (C.Bo Zb)) = C.dd c (C.Bo Zb) := fun c => by rw [← dd_conj, hB]
  have e2 : ∀ c, SF.conj (C.dd c Zb) = C.dd c Zb := fun c => by rw [← dd_conj, h]
  rw [LZl, LZl, trl_conj, Bl_conj hξ]
  simp only [dl_conj, map_add, map_sub, map_mul (SF.conj : Prof →+* Prof), h2, e1, e2]

theorem LZl_rfl4 {Zb : Prof} (h : rfl4 Zb = Zb) (hs : SupZ 1 Zb) (hp : PerT C.P Zb) (i : ℕ × ℤ) {ξ : Prof}
    {R : ℝ} (hξ : SupZ R ξ) (hξp : PerT C.P ξ) :
    C.LZl Zb (i.1, -i.2) (rfl4 ξ) = rfl4 (C.LZl Zb i ξ) := by
  have h2 : ∀ c : ℂ, rfl4 (const c : Prof) = const c := fun _ => rfl
  have hB : rfl4 (C.Bo Zb) = C.Bo Zb := by rw [← Bo_rfl4 hp hs, h]
  have e1 : ∀ c, rfl4 (C.dd c (C.Bo Zb)) = -C.dd c (C.Bo Zb) := fun c => by
    have := dd_rfl4 (C := C) c (C.Bo Zb)
    rw [hB] at this; exact neg_eq_iff_eq_neg.1 this.symm
  have e2 : ∀ c, rfl4 (C.dd c Zb) = -C.dd c Zb := fun c => by
    have := dd_rfl4 (C := C) c Zb
    rw [h] at this; exact neg_eq_iff_eq_neg.1 this.symm
  rw [LZl, LZl, trl_rfl4, Bl_rfl4 hξp hξ]
  simp only [dl_rfl4, map_add, map_sub, map_mul (rfl4 : Prof →+* Prof), h2, e1, e2]
  ring

theorem trl_const_mul (i : ℕ × ℤ) (c : ℂ) (F : Prof) : C.trl i (const c * F) = const c * C.trl i F := by
  have h : C.tr (const c) = 0 := by rw [tr_eq]; simp only [pd_const]; ring
  rw [trl_eq, trl_eq, Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]; ring

theorem LZl_add (Zb : Prof) (i : ℕ × ℤ) {ξ ξ' : Prof} {R : ℝ} (h : SupZ R ξ) (h' : SupZ R ξ') :
    C.LZl Zb i (ξ + ξ') = C.LZl Zb i ξ + C.LZl Zb i ξ' := by
  rw [LZl, LZl, LZl, trl_add, Bl_add h h']
  simp only [dl_add]; ring

end Config

end MHD
