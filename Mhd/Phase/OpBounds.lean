/-
The size of the operators `d_a`, `𝓛`, `𝓣` and of the bracket (Section 5.1 of the paper), and their
averages in `θ` (Lemma 5.2).
-/
import Mhd.Phase.SlowBound

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ} {s : ℕ} {J : Config k → Set ℝ} {ς ς' ς'' : Weight k 4} {a b d : ℤ} {F K : Fam k 4 ℂ}

/-! ### The coefficients -/

section Coeffs

variable (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia)
include hJ

theorem isO_ya0_sub : IsO (fr4 J (s + 1)) (fun C => C.ya 0 - 1) (Wt (-1) one1) :=
  (((isO_YY_sub (k := k) (s := s) 0).pdz (i := 1) (by decide)).mono_J hJ le_rfl).congr' fun C => by
    rw [map_sub, Config.ya]
    change pd 1 (C.YY 0) - pd 1 (X 1) = pd 1 (C.YY 0) - 1
    rw [pd_X_self]

theorem isO_ya1 : IsO (fr4 J (s + 1)) (fun C => C.ya 1) (Wt (-1) one1) :=
  (((isO_YY_sub (k := k) (s := s) 0).pdz (i := 2) (by decide)).mono_J hJ le_rfl).congr' fun C => by
    rw [map_sub, Config.ya]
    change pd 2 (C.YY 0) - pd 2 (X 1) = pd 2 (C.YY 0)
    rw [pd_X_ne (by decide), sub_zero]

theorem isO_ya (c : Fin 2) : IsO (fr4 J (s + 1)) (fun C => C.ya c) (Wt 0 one1) := by
  fin_cases c
  · exact (((isO_ya0_sub (s := s) hJ).up (by norm_num)).add isO_one).congr' fun C => by
      change C.ya 0 - 1 + 1 = C.ya 0; ring
  · exact (isO_ya1 hJ).up (by norm_num)

theorem isO_gm (i j : Fin 2) : IsO (fr4 J s) (fun C => C.gm i j) (Wt 0 one1) :=
  ((isO_psii' hJ i 0).coef_mul (isO_psii' hJ j 0) (by norm_num)).add
    ((isO_psii' hJ i 1).coef_mul (isO_psii' hJ j 1) (by norm_num))

theorem isO_kap' : IsO (fr4 J s) (fun C => C.kap) (Wt 0 one1) := (isO_kap (s := s)).mono_J hJ le_rfl
theorem isO_kapi' : IsO (fr4 J s) (fun C => C.kapi) (Wt 0 one1) := (isO_kapi (s := s)).mono_J hJ le_rfl

theorem isO_vh' (c : Fin 2) : IsO (fr4 J (s + 1)) (fun C => C.vh c) (Wt (-1) one1) :=
  (isO_vh c).mono_J hJ le_rfl

theorem isO_νe : IsO (fr4 J (s + 1)) (fun C => const C.ν * C.ee 0) (Wt (-3) one1) :=
  (isO_ν_ee 0).mono_J hJ le_rfl

end Coeffs

theorem Config.νinv_eq (C : Config k) : C.ν⁻¹ = C.Λ ^ (1 - (qq k : ℤ)) := by
  have h := qq_ge k
  rw [C.ν_eq, ← zpow_natCast, ← zpow_neg]
  congr 1; omega

theorem Config.ν_eq' (C : Config k) : C.ν = C.Λ ^ ((qq k : ℤ) - 1) := by
  have h := qq_ge k
  rw [C.ν_eq, ← zpow_natCast]
  congr 1; omega

theorem IsO.νinv_mul (h : IsO (fr4 J s) F (Wt a ς)) (hd : a + 1 - qq k ≤ d) :
    IsO (fr4 J s) (fun C => const ((C.ν⁻¹ : ℝ) : ℂ) * F C) (Wt d ς) := by
  refine h.const_wt (a := 1 - (qq k : ℤ)) ⟨0, Eventually.of_forall fun C => ?_⟩ (by linarith)
  rw [pow_zero, one_mul, C.νinv_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Λz_pos C _)]

theorem IsO.ν_mul (h : IsO (fr4 J s) F (Wt a ς)) (hd : a + qq k - 1 ≤ d) :
    IsO (fr4 J s) (fun C => const ((C.ν : ℝ) : ℂ) * F C) (Wt d ς) := by
  refine h.const_wt (a := (qq k : ℤ) - 1) ⟨0, Eventually.of_forall fun C => ?_⟩ (by linarith)
  rw [pow_zero, one_mul, C.ν_eq', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Λz_pos C _)]

theorem IsO.Γ_mul (h : IsO (fr4 J s) F (Wt a ς)) (hd : a + 200 ≤ d) :
    IsO (fr4 J s) (fun C => const ((C.Γ : ℝ) : ℂ) * F C) (Wt d ς) := by
  refine h.const_wt (a := 200) ⟨0, Eventually.of_forall fun C => ?_⟩ (by linarith)
  rw [pow_zero, one_mul, C.Γ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos C.Λ_pos _)]
  exact le_of_eq (zpow_natCast C.Λ 200).symm

/-! ### The operators -/

section Ops

variable (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia)
include hJ

/-- `d₁F - ∂_θF` gains a factor `Λ⁻¹`. -/
theorem IsO.dd0_sub (h : IsO (fr4 J (s + 1)) F (Wt a ς)) :
    IsO (fr4 J (s + 1)) (fun C => C.dd 0 (F C) - SF.pd 3 (F C)) (Wt (a - 1) ς) := by
  have hq := qq_ge k
  have h1 := ((isO_ya0_sub (s := s) hJ).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 3) (by decide))
    (d := a - 1) (by linarith)
  have h2 := (h.pdz (i := 1) (by decide)).νinv_mul (d := a - 1) (by omega)
  refine (h1.add h2).congr' fun C => ?_
  rw [Config.dd_eq, map_sub, map_one]
  change _ = SF.ofReal (C.ya 0) * SF.pd 3 (F C) + const ((C.ν⁻¹ : ℝ) : ℂ) * SF.pd 1 (F C) - SF.pd 3 (F C)
  ring

/-- `d₂F` gains a factor `Λ⁻¹`. -/
theorem IsO.dd1 (h : IsO (fr4 J (s + 1)) F (Wt a ς)) :
    IsO (fr4 J (s + 1)) (fun C => C.dd 1 (F C)) (Wt (a - 1) ς) := by
  have hq := qq_ge k
  have h1 := ((isO_ya1 (s := s) hJ).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 3) (by decide))
    (d := a - 1) (by linarith)
  have h2 := (h.pdz (i := 2) (by decide)).νinv_mul (d := a - 1) (by omega)
  exact (h1.add h2).congr' fun C => (Config.dd_eq C 1 (F C)).symm

theorem IsO.dd (h : IsO (fr4 J (s + 1)) F (Wt a ς)) (c : Fin 2) :
    IsO (fr4 J (s + 1)) (fun C => C.dd c (F C)) (Wt a ς) := by
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · exact (((h.dd0_sub hJ).up (by linarith)).add (h.pdz (i := 3) (by decide))).congr' fun C => by
      ring
  · exact (h.dd1 hJ).up (by linarith)

/-- `𝓛F - κ ∂_θ²F` gains a factor `Λ⁻¹`. -/
theorem IsO.lp_sub (h : IsO (fr4 J (s + 1)) F (Wt a ς)) :
    IsO (fr4 J (s + 1)) (fun C => C.lp (F C) - rc C.kap * SF.pd 3 (SF.pd 3 (F C))) (Wt (a - 1) ς) := by
  have h3 := h.pdz (i := 3) (by decide)
  have k1 := ((isO_kap' (s := s + 1) hJ).ofReal (𝕜 := ℂ)).coef_mul
    (((h.dd0_sub hJ).dd hJ 0).add (h3.dd0_sub hJ)) (d := a - 1) (by linarith)
  have k2 := (((isO_numeral (2 : ℂ)).coef_mul ((isO_gm (s := s + 1) hJ 0 1).ofReal (𝕜 := ℂ)) (d := 0)
    (by norm_num))).coef_mul ((h.dd1 hJ).dd hJ 0) (d := a - 1) (by linarith)
  have k3 := ((isO_gm (s := s + 1) hJ 1 1).ofReal (𝕜 := ℂ)).coef_mul ((h.dd1 hJ).dd hJ 1)
    (d := a - 1) (by linarith)
  refine ((k1.add k2).add k3).congr' fun C => ?_
  have e2 : (const (2 : ℂ) : Prof) = 2 := map_ofNat const 2
  rw [Config.lp_eq, Config.gm_zero_zero, e2]
  simp only [map_sub]
  ring

theorem IsO.lp (h : IsO (fr4 J (s + 1)) F (Wt a ς)) :
    IsO (fr4 J (s + 1)) (fun C => C.lp (F C)) (Wt a ς) := by
  have h1 := ((isO_kap' (s := s + 1) hJ).ofReal (𝕜 := ℂ)).coef_mul
    ((h.pdz (i := 3) (by decide)).pdz (i := 3) (by decide)) (d := a) (by linarith)
  exact (((h.lp_sub hJ).up (by linarith)).add h1).congr' fun C => by ring

/-- `𝓣F - ∂ₜF` gains a factor `Λ⁻¹`. -/
theorem IsO.tr_sub (h : IsO (fr4 J (s + 1)) F (Wt a ς)) :
    IsO (fr4 J (s + 1)) (fun C => C.tr (F C) - SF.pd 0 (F C)) (Wt (a - 1) ς) := by
  have h1 := ((isO_vh' (s := s) hJ 0).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 1) (by decide))
    (d := a - 1) (by linarith)
  have h2 := ((isO_vh' (s := s) hJ 1).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 2) (by decide))
    (d := a - 1) (by linarith)
  have h3 := ((isO_νe (s := s) hJ).ofReal (𝕜 := ℂ)).coef_mul (h.pdz (i := 3) (by decide))
    (d := a - 1) (by linarith)
  refine ((h1.add h2).add h3).congr' fun C => ?_
  rw [Config.tr_eq]; ring

theorem IsO.tr (h : IsO (fr4 J (s + 1)) F (Wt a ς)) (hd : a + s + 1 ≤ d) :
    IsO (fr4 J (s + 1)) (fun C => C.tr (F C)) (Wt d ς) :=
  (((h.tr_sub hJ).up (by linarith)).add (h.pd0 (d := d) (by push_cast; linarith))).congr'
    fun C => by ring

/-- (5.5): the bracket gains a factor `ν⁻¹`. -/
theorem IsO.brk (h : IsO (fr4 J (s + 1)) F (Wt a ς)) (h' : IsO (fr4 J (s + 1)) K (Wt b ς'))
    (hw : WLe (fr4 J (s + 1)) (fun C p => ς C p * ς' C p) ς'') (hd : a + b + 1 - qq k ≤ d) :
    IsO (fr4 J (s + 1)) (fun C => C.brk (F C) (K C)) (Wt d ς'') := by
  have hq := qq_ge k
  have m : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      IsO (fr4 J (s + 1)) (fun C => SF.pd i (F C) * SF.pd j (K C)) (Wt (a + b) ς'') :=
    fun i j hi hj => (h.pdz hi).mul_wt (h'.pdz hj) hw le_rfl
  have k1 := ((isO_ya (s := s) hJ 0).ofReal (𝕜 := ℂ)).coef_mul
    ((m 3 2 (by decide) (by decide)).sub (m 2 3 (by decide) (by decide))) (d := a + b) (by linarith)
  have k2 := ((isO_ya (s := s) hJ 1).ofReal (𝕜 := ℂ)).coef_mul
    ((m 3 1 (by decide) (by decide)).sub (m 1 3 (by decide) (by decide))) (d := a + b) (by linarith)
  have k3 := ((m 1 2 (by decide) (by decide)).sub (m 2 1 (by decide) (by decide))).νinv_mul
    (d := a + b) (by omega)
  refine (((k1.sub k2).add k3).νinv_mul (d := d) (by linarith)).congr' fun C => ?_
  rw [Config.brk_eq]
  simp only [Config.dd_eq]
  change _ = (SF.ofReal (C.ya 0) * SF.pd 3 (F C) + const ((C.ν⁻¹ : ℝ) : ℂ) * SF.pd 1 (F C)) *
      (SF.ofReal (C.ya 1) * SF.pd 3 (K C) + const ((C.ν⁻¹ : ℝ) : ℂ) * SF.pd 2 (K C)) -
    (SF.ofReal (C.ya 1) * SF.pd 3 (F C) + const ((C.ν⁻¹ : ℝ) : ℂ) * SF.pd 2 (F C)) *
      (SF.ofReal (C.ya 0) * SF.pd 3 (K C) + const ((C.ν⁻¹ : ℝ) : ℂ) * SF.pd 1 (K C))
  ring

end Ops

/-! ### Supports, periodicity -/

namespace Config

variable {C : Config k} {F K : Prof} {R : ℝ}

theorem _root_.MHD.SupZ.dd (h : SupZ R F) (c : Fin 2) : SupZ R (C.dd c F) := by
  rw [dd_eq]; exact ((h.pd 3).mul_left _).add ((h.pd _).mul_left _)
theorem _root_.MHD.SupZ.lp (h : SupZ R F) : SupZ R (C.lp F) := by
  rw [lp_eq]
  exact ((((h.dd 0).dd 0).mul_left _).add (((h.dd 1).dd 0).mul_left _)).add (((h.dd 1).dd 1).mul_left _)
theorem _root_.MHD.SupZ.tr (h : SupZ R F) : SupZ R (C.tr F) := by
  rw [tr_eq]
  exact (((h.pd 0).add ((h.pd 1).mul_left _)).add ((h.pd 2).mul_left _)).add ((h.pd 3).mul_left _)
theorem _root_.MHD.SupZ.brk_left (h : SupZ R F) (K : Prof) : SupZ R (C.brk F K) := by
  rw [brk_eq]; exact ((h.dd 0).mul_right _).sub ((h.dd 1).mul_right _)
theorem _root_.MHD.SupZ.brk_right (h : SupZ R K) (F : Prof) : SupZ R (C.brk F K) := by
  rw [brk_eq]; exact ((h.dd 1).mul_left _).sub ((h.dd 0).mul_left _)

theorem slow_gm (i j : Fin 2) : Slow (rc (C.gm i j)) := by
  rw [Slow, pd_ofReal, C.pd_gm (by decide), map_zero]
theorem slow_kap : Slow (rc C.kap) := by rw [Slow, pd_ofReal, pd_kap_ne C (by decide), map_zero]
theorem slow_kapi : Slow (rc C.kapi) := by rw [Slow, pd_ofReal, pd_kapi_ne C (by decide), map_zero]
theorem slow_vh (c : Fin 2) : Slow (rc (C.vh c)) := by rw [Slow, pd_ofReal, pd3_vh, map_zero]
theorem slow_νe : Slow (rc (const C.ν * C.ee 0)) := by
  rw [Slow, pd_ofReal, ee, adz]
  simp only [pd_mul, map_add, pd_const, pd3_vh, pd_comm 3 0, pd_comm 3 1, pd_comm 3 2, pd3_YY, map_zero,
    mul_zero, add_zero]

theorem _root_.MHD.Slow.dd (h : Slow F) (c : Fin 2) : Slow (C.dd c F) := by
  rw [dd_eq]
  exact ((C.slow_ya c).rc.mul (h.pd 3)).add ((Slow.const _).mul (h.pd _))
theorem _root_.MHD.Slow.lp (h : Slow F) : Slow (C.lp F) := by
  rw [lp_eq]
  have two : Slow (2 : Prof) := by
    have : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [this]; exact Slow.const _
  exact (((slow_gm 0 0).mul ((h.dd 0).dd 0)).add ((two.mul (slow_gm 0 1)).mul ((h.dd 1).dd 0))).add
    ((slow_gm 1 1).mul ((h.dd 1).dd 1))
theorem _root_.MHD.Slow.tr (h : Slow F) : Slow (C.tr F) := by
  rw [tr_eq]
  exact (((h.pd 0).add ((slow_vh 0).mul (h.pd 1))).add ((slow_vh 1).mul (h.pd 2))).add
    (slow_νe.mul (h.pd 3))
theorem _root_.MHD.Slow.brk (h : Slow F) (h' : Slow K) : Slow (C.brk F K) := by
  rw [brk_eq, sub_eq_add_neg]
  exact ((h.dd 0).mul (h'.dd 1)).add ((h.dd 1).mul (h'.dd 0)).neg

variable {P : ℝ}

theorem _root_.MHD.PerT.dd (h : PerT P F) (c : Fin 2) : PerT P (C.dd c F) := by
  rw [dd_eq]
  exact ((C.slow_ya c).rc.perT.mul (h.pd 3)).add ((Slow.const _).perT.mul (h.pd _))
theorem _root_.MHD.PerT.lp (h : PerT P F) : PerT P (C.lp F) := by
  rw [lp_eq]
  have two : Slow (2 : Prof) := by
    have : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [this]; exact Slow.const _
  exact (((slow_gm 0 0).perT.mul ((h.dd 0).dd 0)).add ((two.mul (slow_gm 0 1)).perT.mul ((h.dd 1).dd 0))).add
    ((slow_gm 1 1).perT.mul ((h.dd 1).dd 1))
theorem _root_.MHD.PerT.tr (h : PerT P F) : PerT P (C.tr F) := by
  rw [tr_eq]
  exact (((h.pd 0).add ((slow_vh 0).perT.mul (h.pd 1))).add ((slow_vh 1).perT.mul (h.pd 2))).add
    (slow_νe.perT.mul (h.pd 3))
theorem _root_.MHD.PerT.brk (h : PerT P F) (h' : PerT P K) : PerT P (C.brk F K) := by
  rw [brk_eq]
  exact ((h.dd 0).mul (h'.dd 1)).sub ((h.dd 1).mul (h'.dd 0))

/-! ### Conjugation and reflection -/

theorem dd_conj (c : Fin 2) (F : Prof) : C.dd c (SF.conj F) = SF.conj (C.dd c F) := by
  simp only [dd_eq, pd_conj, map_add, map_mul, conj_ofReal, conj_const]
  rw [show (starRingEnd ℂ) ((C.ν⁻¹ : ℝ) : ℂ) = ((C.ν⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]

theorem lp_conj (F : Prof) : C.lp (SF.conj F) = SF.conj (C.lp F) := by
  have e2 : SF.conj (2 : Prof) = 2 := map_ofNat _ 2
  simp only [lp_eq, dd_conj, map_add, map_mul, conj_ofReal, e2]

theorem brk_conj (F K : Prof) : C.brk (SF.conj F) (SF.conj K) = SF.conj (C.brk F K) := by
  simp only [brk_eq, dd_conj, map_sub, map_mul]

theorem tr_conj (F : Prof) : C.tr (SF.conj F) = SF.conj (C.tr F) := by
  simp only [tr_eq, pd_conj, map_add, map_mul (SF.conj : Prof →+* Prof), conj_ofReal]

theorem rfl4_YY (c : Fin 2) : rfl4 (C.YY c) = -C.YY c := by
  ext p; rw [rfl4_apply, C.YY_refl]; rfl

theorem rfl4_ya (c : Fin 2) : rfl4 (C.ya c) = C.ya c := by
  have h := pd_rfl4_ne (C.YY 0) (zi_ne_zero c)
  rw [rfl4_YY, map_neg] at h
  exact (neg_injective h).symm

theorem rfl4_vh (c : Fin 2) : rfl4 (C.vh c) = -C.vh c := by
  ext p; rw [rfl4_apply, C.vh_refl]; rfl

theorem rfl4_gm (i j : Fin 2) : rfl4 (C.gm i j) = C.gm i j := by
  have : ∀ i j, rfl4 (C.psii i j) = C.psii i j := by
    intro i j; rw [← lift_psiiT]; rfl
  simp only [gm, map_add, map_mul, this]

theorem rfl4_ee : rfl4 (const C.ν * C.ee 0) = -(const C.ν * C.ee 0) := by
  have h1 := pd_rfl4_ne (C.YY 0) (i := 1) (by decide)
  have h2 := pd_rfl4_ne (C.YY 0) (i := 2) (by decide)
  have h0 := pd0_rfl4 (C.YY 0)
  rw [rfl4_YY, map_neg] at h0 h1 h2
  have h1' := neg_injective h1
  have h2' := neg_injective h2
  have ec : rfl4 (const C.ν : SF (Pt 4) ℝ) = const C.ν := rfl
  rw [ee, adz, map_mul, ec, map_add, map_add, map_mul, map_mul, rfl4_vh, rfl4_vh, ← h0, ← h1', ← h2']
  ring

theorem dd_rfl4 (c : Fin 2) (F : Prof) : C.dd c (rfl4 F) = -rfl4 (C.dd c F) := by
  have ec : ∀ c : ℂ, rfl4 (const c : Prof) = const c := fun _ => rfl
  rw [dd_eq, dd_eq, pd_rfl4_ne _ (by decide), pd_rfl4_ne _ (zi_ne_zero c), map_add, map_mul, map_mul,
    ec, rfl4_ofReal, rfl4_ya]
  ring

theorem lp_rfl4 (F : Prof) : C.lp (rfl4 F) = rfl4 (C.lp F) := by
  have e2 : rfl4 (2 : Prof) = 2 := map_ofNat _ 2
  simp only [lp_eq, dd_rfl4, map_neg, map_add, map_mul, e2, rfl4_ofReal, rfl4_gm, neg_neg]

theorem brk_rfl4 (F K : Prof) : C.brk (rfl4 F) (rfl4 K) = rfl4 (C.brk F K) := by
  simp only [brk_eq, dd_rfl4, map_sub, map_mul]; ring

theorem tr_rfl4 (F : Prof) : C.tr (rfl4 F) = rfl4 (C.tr F) := by
  simp only [tr_eq, pd0_rfl4, pd_rfl4_ne F (i := 1) (by decide), pd_rfl4_ne F (i := 2) (by decide),
    pd_rfl4_ne F (i := 3) (by decide), map_add, map_mul (rfl4 : Prof →+* Prof), rfl4_ofReal, rfl4_vh,
    rfl4_ee, map_neg]
  ring

/-! ### Averages: (5.6)-(5.9) -/

/-- (5.6): `𝖬 d_aF = ν⁻¹ ∂_{z_a} 𝖬F`. -/
theorem av_dd (h : PerT C.P F) (c : Fin 2) :
    C.av (C.dd c F) = const ((C.ν⁻¹ : ℝ) : ℂ) * pd (zi c) (C.av F) := by
  rw [dd_eq, av_add, av_slow_mul (C.slow_ya c).rc, av_pd3 h, mul_zero, zero_add, av_const_mul, pd_av]

/-- On slow functions `d_a = ν⁻¹ ∂_{z_a}`. -/
theorem dd_slow (h : Slow F) (c : Fin 2) : C.dd c F = const ((C.ν⁻¹ : ℝ) : ℂ) * pd (zi c) F := by
  rw [dd_eq, h, mul_zero, zero_add]

/-- On slow functions `𝓛 = ν⁻² G^{ab} ∂_{z_a} ∂_{z_b}`. -/
theorem lp_slow (h : Slow F) : C.lp F = const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.slap F := by
  have h1 := fun c => (h.pd (zi c))
  have h2 : ∀ c, Slow (const ((C.ν⁻¹ : ℝ) : ℂ) * pd (zi c) F : Prof) := fun c => (Slow.const _).mul (h1 c)
  rw [lp_eq, dd_slow h 0, dd_slow h 1, dd_slow (h2 0) 0, dd_slow (h2 1) 0, dd_slow (h2 1) 1, slap]
  simp only [pd_mul, pd_const, mul_zero, add_zero]
  change rc (C.gm 0 0) * (const _ * (const _ * pd 1 (pd 1 F))) +
    2 * rc (C.gm 0 1) * (const _ * (const _ * pd 1 (pd 2 F))) +
    rc (C.gm 1 1) * (const _ * (const _ * pd 2 (pd 2 F))) = _
  ring

theorem av_lp (h : PerT C.P F) : C.av (C.lp F) = const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.slap (C.av F) := by
  have two : Slow (2 : Prof) := by
    have : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [this]; exact Slow.const _
  have h1 : C.av (C.lp F) = C.lp (C.av F) := by
    have hs := slow_av h
    have e : ∀ c c', C.av (C.dd c (C.dd c' F)) = C.dd c (C.dd c' (C.av F)) := by
      intro c c'
      rw [av_dd (h.dd c'), av_dd h, dd_slow hs, dd_slow ((Slow.const _).mul (hs.pd _))]
    rw [lp_eq, lp_eq, av_add, av_add, av_slow_mul (slow_gm 0 0), av_slow_mul (two.mul (slow_gm 0 1)),
      av_slow_mul (slow_gm 1 1), e, e, e]
  rw [h1, lp_slow (slow_av h)]

/-- (5.7): the average of a bracket. -/
theorem av_brk (hF : PerT C.P F) (hK : PerT C.P K) : C.av (C.brk F K) = const ((C.ν⁻¹ : ℝ) : ℂ) *
    (pd 2 (C.av (C.dd 0 F * K)) - pd 1 (C.av (C.dd 1 F * K))) := by
  rw [brk, brD_eq_div C.dd_comm, av_sub, av_dd ((hF.dd 0).mul hK), av_dd ((hF.dd 1).mul hK)]
  change const _ * pd 2 _ - const _ * pd 1 _ = _
  ring

variable (C) in
/-- The quadratic expressions `𝒬^{bi}`. -/
def QQ (c i : Fin 2) (F K : Prof) : Prof :=
  quadD (C.dd c) (C.dd 0) (C.dd 1) (rc (C.gm i 0)) (rc (C.gm i 1)) F K

theorem gm_comm (i j : Fin 2) : C.gm i j = C.gm j i := by simp only [gm]; ring

/-- (5.9): the average of `[F, 𝓛K] + [K, 𝓛F]` contains a factor `ν⁻²`. -/
theorem av_brk_lp (hF : PerT C.P F) (hK : PerT C.P K) :
    C.av (C.brk F (C.lp K) + C.brk K (C.lp F)) = const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 *
      (pd 2 (pd 1 (C.av (C.QQ 0 0 F K))) + pd 2 (pd 2 (C.av (C.QQ 0 1 F K))) -
        pd 1 (pd 1 (C.av (C.QQ 1 0 F K))) - pd 1 (pd 2 (C.av (C.QQ 1 1 F K)))) := by
  have hQ : ∀ c i, PerT C.P (C.QQ c i F K) := by
    intro c i
    exact ((slow_gm i 0).perT.mul (((hF.dd c).mul (hK.dd 0)).add ((hK.dd c).mul (hF.dd 0)))).add
      ((slow_gm i 1).perT.mul (((hF.dd c).mul (hK.dd 1)).add ((hK.dd c).mul (hF.dd 1))))
  have h := brD_lapD_eq (d₁ := C.dd 0) (d₂ := C.dd 1) (g₁₁ := rc (C.gm 0 0)) (g₁₂ := rc (C.gm 0 1))
    (g₂₂ := rc (C.gm 1 1)) C.dd_comm (C.dd_gm 0 0 0) (C.dd_gm 1 0 0) (C.dd_gm 0 0 1) (C.dd_gm 1 0 1)
    (C.dd_gm 0 1 1) (C.dd_gm 1 1 1) F K
  have h' : C.brk F (C.lp K) + C.brk K (C.lp F) = C.dd 1 (C.dd 0 (C.QQ 0 0 F K)) +
      C.dd 1 (C.dd 1 (C.QQ 0 1 F K)) - C.dd 0 (C.dd 0 (C.QQ 1 0 F K)) -
      C.dd 0 (C.dd 1 (C.QQ 1 1 F K)) := by
    have e : C.gm 1 0 = C.gm 0 1 := gm_comm 1 0
    simp only [QQ, e]
    exact h
  have e : ∀ (G : Prof), PerT C.P G → ∀ c c', C.av (C.dd c (C.dd c' G)) =
      const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * pd (zi c) (pd (zi c') (C.av G)) := by
    intro G hG c c'
    rw [av_dd (hG.dd c'), av_dd hG]
    simp only [pd_mul, pd_const, mul_zero, add_zero]
    ring
  rw [h', av_sub, av_sub, av_add, e _ (hQ 0 0), e _ (hQ 0 1), e _ (hQ 1 0), e _ (hQ 1 1)]
  change const _ ^ 2 * pd 2 (pd 1 _) + const _ ^ 2 * pd 2 (pd 2 _) - const _ ^ 2 * pd 1 (pd 1 _) -
    const _ ^ 2 * pd 1 (pd 2 _) = _
  ring

end Config

end MHD
