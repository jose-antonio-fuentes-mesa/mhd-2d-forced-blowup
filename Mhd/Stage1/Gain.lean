/-
Lemma 6.5 of the paper: the terms of the complete system which are not in the model problem gain a
factor `Λ⁻¹`.
-/
import Mhd.Stage1.Solver

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-- The linear perturbation `𝖯_A(X)`. -/
def PA (A Z : Prof) : Prof :=
  (C.tr A - pd 0 A) - (sgp C.sigma * C.dd 0 (C.NS Z) - rc (lift 0 C.sigM) * C.In Z)
/-- The linear perturbation `𝖯_Z(X)`. -/
def PZ (A Z : Prof) : Prof :=
  (C.tr Z - pd 0 Z) - (sgp C.sigma * C.dd 0 (C.lp A) - rc (lift 0 C.sigP) * pd 3 (pd 3 (pd 3 A)))
/-- The quadratic term `𝖰_A(X, X')`. -/
def QA (Z A' : Prof) : Prof := const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo Z) A'
/-- The quadratic term `𝖰_Z(X, X')`. -/
def QZ (A Z A' Z' : Prof) : Prof :=
  const ((C.Γ : ℝ) : ℂ) * (C.brk (C.Bo Z) Z' - C.brk A (C.lp A'))

variable {C}

/-- (6.12), first equation. -/
theorem RA_split (A Z : Prof) : C.RA C.sigma A Z =
    (pd 0 A - rc (lift 0 C.sigM) * C.In Z) + C.PA A Z + C.QA Z A := by
  rw [RA, PA, QA]; ring

/-- (6.12), second equation. -/
theorem RZ_split (A Z : Prof) : C.RZ C.sigma A Z =
    (pd 0 Z - rc (lift 0 C.sigP) * pd 3 (pd 3 (pd 3 A))) + C.PZ A Z + C.QZ A Z A Z := by
  rw [RZ, PZ, QZ]; ring

end Config

section Classes

variable {a b : ℤ} {A Z A' Z' : Fam k 4 ℂ}

/-- The coefficients with the weight `𝗉`. -/
theorem IsO.wp_mul {σ : Config k → SF ℝ ℝ} {F : Fam k 4 ℂ} {c d : ℤ}
    (hσ : IsO (fr4 J1 1) (fun C => (lift 0 (σ C) : SF (Pt 4) ℝ)) (Wt c wp))
    (hF : IsO (fr4 J1 1) F (Wt a ww)) (h : c + a ≤ d) :
    IsO (fr4 J1 1) (fun C => rc (lift 0 (σ C)) * F C) (Wt d wpw) :=
  (hσ.ofReal (𝕜 := ℂ)).mul_wt hF wle_wp_mul_ww h

theorem IsO.toP {F : Fam k 4 ℂ} (h : IsO (fr4 J1 1) F (Wt a ww)) : IsO (fr4 J1 1) F (Wt a wpw) :=
  h.wt_mono wle_ww_wpw

/-- (6.13): `d_a 𝓑Z = O(δ𝗐)`. -/
theorem InX.ddBo (h : InX a A Z) (c : Fin 2) :
    IsO (fr4 J1 1) (fun C => C.dd c (C.Bo (Z C))) (Wt a ww) := by
  have hq := qq_ge k
  have h1 := (h.clZ.NS (s := 0) ev_J1_sub timeW_ww.thInd).dd (s := 0) ev_J1_sub c
  have h2 := ((h.clM.Sl (s := 1) ev_J1_sub timeW_ww fun C => (h.supZ C).nav).pdz (zi_ne_zero c)).νinv_mul
    (d := a) (by omega)
  refine (h1.add h2).congr' fun C => ?_
  rw [Config.Bo, map_add, Config.dd_slow (Config.slow_Sl _)]

/-- The quadratic expressions `𝒬^{bi}`. -/
theorem isO_QQ {F K : Fam k 4 ℂ} {ς ς' ς'' : Weight k 4}
    (hF : ∀ c, IsO (fr4 J1 1) (fun C => C.dd c (F C)) (Wt a ς))
    (hK : ∀ c, IsO (fr4 J1 1) (fun C => C.dd c (K C)) (Wt b ς'))
    (hw : WLe (fr4 J1 1) (fun C p => ς C p * ς' C p) ς'') (c i : Fin 2) :
    IsO (fr4 J1 1) (fun C => C.QQ c i (F C) (K C)) (Wt (a + b) ς'') := by
  have m : ∀ c c', IsO (fr4 J1 1) (fun C => C.dd c (F C) * C.dd c' (K C) + C.dd c (K C) * C.dd c' (F C))
      (Wt (a + b) ς'') := fun c c' =>
    ((hF c).mul_wt (hK c') hw le_rfl).add
      (((hF c').mul_wt (hK c) hw le_rfl).congr' fun C => mul_comm _ _)
  exact (((isO_gm (s := 1) ev_J1_sub i 0).ofReal (𝕜 := ℂ)).coef_mul (m c 0) (by linarith)).add
    (((isO_gm (s := 1) ev_J1_sub i 1).ofReal (𝕜 := ℂ)).coef_mul (m c 1) (by linarith))

/-- The brackets with `𝓑Z`. -/
theorem InX.brkBo (h : InX a A Z) {K : Fam k 4 ℂ} (hK : IsO (fr4 J1 1) K (Wt b ww)) :
    IsO (fr4 J1 1) (fun C => const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo (Z C)) (K C)) (Wt (a + b - 1) wpw) := by
  have hq := qq_ge k
  have h1 := (h.clZ.NS (s := 0) ev_J1_sub timeW_ww.thInd).brk (s := 0) ev_J1_sub hK
    (ς'' := wpw) wle_ww_mul_ww (d := a + b - 201) (by omega)
  have h2 := (h.clM.Sl (s := 1) ev_J1_sub timeW_ww fun C => (h.supZ C).nav).brk (s := 0) ev_J1_sub hK
    (ς'' := wpw) wle_ww_mul_ww (d := a + b - 201) (by omega)
  refine ((h1.add h2).Γ_mul (d := a + b - 1) (by linarith)).congr' fun C => ?_
  rw [Config.Bo, Config.brk_add_left]

/-- **Lemma 6.5**, the linear terms. -/
theorem InX.gainP (h : InX a A Z) :
    InY (a - 1) (fun C => C.PA (A C) (Z C)) (fun C => C.PZ (A C) (Z C)) := by
  have hq := qq_ge k
  have h33 : (3 : Fin 4) ≠ 0 := by decide
  have hslow : ∀ f : SF ℝ ℝ, Slow (rc (lift 0 f)) := fun f => Slow.rc (slow_lift f)
  refine ⟨fun C => ?_, fun C => ?_, fun C => ?_, fun C => ?_, ?_, ?_, ?_⟩
  · exact ((h.perA C).tr.sub ((h.perA C).pd 0)).sub
      (((hslow _).perT.mul ((h.perZ C).NS.dd 0)).sub ((hslow _).perT.mul (h.perZ C).In))
  · exact ((h.perZ C).tr.sub ((h.perZ C).pd 0)).sub
      (((hslow _).perT.mul ((h.perA C).lp.dd 0)).sub ((hslow _).perT.mul ((((h.perA C).pd 3).pd 3).pd 3)))
  · exact ((h.supA C).tr.sub ((h.supA C).pd 0)).sub
      ((((h.supZ C).NS.dd 0).mul_left _).sub ((h.supZ C).In.mul_left _))
  · exact ((h.supZ C).tr.sub ((h.supZ C).pd 0)).sub
      ((((h.supA C).lp.dd 0).mul_left _).sub ((((h.supA C).pd 3).pd 3).pd 3 |>.mul_left _))
  · -- the equation for `A`
    have h1 := (h.clA.tr_sub (s := 0) ev_J1_sub).toP
    have hN := h.clZ.NS (s := 0) ev_J1_sub timeW_ww.thInd
    have h2 := (isO_sigma (J := J1)).wp_mul ((hN.dd0_sub (s := 0) ev_J1_sub).add
      ((h.clZ.NS_sub (s := 0) ev_J1_sub timeW_ww.thInd).pdz h33)) (d := a - 1) (by linarith)
    have h3 := (isO_sigM_sub (J := J1) J1_ge).wp_mul (h.clZ.In timeW_ww.thInd) (d := a - 1) (by linarith)
    refine (h1.sub (h2.add h3)).congr' fun C => ?_
    have e : pd 3 (C.K2 (Z C)) = rc C.kapi * C.In (Z C) := by
      have hs := Config.slow_kapi (C := C)
      rw [Slow] at hs
      rw [Config.K2, pd_mul, hs, mul_zero, add_zero, Config.pd3_In (h.perZ C).In, Config.av_In (h.perZ C),
        sub_zero]
    have e2 : rc (lift 0 (C.sigma * C.kapiT - C.sigM)) =
        Config.sgp C.sigma * rc C.kapi - rc (lift 0 C.sigM) := by
      rw [map_sub, map_mul, rc_sub, rc_mul]; rfl
    rw [Config.PA, e2, map_sub, e]
    ring
  · -- the equation for `Z`
    have h1 := (h.clZ.tr_sub (s := 0) ev_J1_sub).toP
    have hN := h.clA.lp (s := 0) ev_J1_sub
    have h2 := (isO_sigma (J := J1)).wp_mul ((hN.dd0_sub (s := 0) ev_J1_sub).add
      ((h.clA.lp_sub (s := 0) ev_J1_sub).pdz h33)) (d := a - 1) (by linarith)
    have h3 := (isO_sigP_sub (J := J1) J1_ge).wp_mul (((h.clA.pdz h33).pdz h33).pdz h33)
      (d := a - 1) (by linarith)
    refine (h1.sub (h2.add h3)).congr' fun C => ?_
    have hs := Config.slow_kap (C := C)
    rw [Slow] at hs
    have e2 : rc (lift 0 (C.sigma * C.kapT - C.sigP)) = Config.sgp C.sigma * rc C.kap - rc (lift 0 C.sigP) := by
      rw [map_sub, map_mul, rc_sub, rc_mul]; rfl
    rw [Config.PZ, e2, map_sub, pd_mul, hs]
    ring
  · -- the averages
    have hM := h.clM
    have t1 := (((isO_vh' (s := 0) ev_J1_sub 0).ofReal (𝕜 := ℂ)).coef_mul (hM.pdz (i := 1) (by decide))
      (d := a - 1 + 210) (by linarith)).toP
    have t2 := (((isO_vh' (s := 0) ev_J1_sub 1).ofReal (𝕜 := ℂ)).coef_mul (hM.pdz (i := 2) (by decide))
      (d := a - 1 + 210) (by linarith)).toP
    have hAv := h.clA.av timeW_ww.thInd
    have hsl : IsO (fr4 J1 1) (fun C => C.slap (C.av (A C))) (Wt a ww) :=
      ((((isO_gm (s := 1) ev_J1_sub 0 0).ofReal (𝕜 := ℂ)).coef_mul ((hAv.pdz (i := 1) (by decide)).pdz
        (i := 1) (by decide)) (d := a) (by linarith)).add
      (((isO_numeral (2 : ℂ)).coef_mul ((isO_gm (s := 1) ev_J1_sub 0 1).ofReal (𝕜 := ℂ)) (d := 0)
        (by norm_num)).coef_mul ((hAv.pdz (i := 2) (by decide)).pdz (i := 1) (by decide)) (d := a)
        (by linarith))).add
      (((isO_gm (s := 1) ev_J1_sub 1 1).ofReal (𝕜 := ℂ)).coef_mul ((hAv.pdz (i := 2) (by decide)).pdz
        (i := 2) (by decide)) (d := a) (by linarith))
    have t3 := (isO_sigma (J := J1)).wp_mul ((hsl.pdz (i := 1) (by decide)).νinv_mul
      (d := a - 1 + 210) (by omega)) (d := a - 1 + 210) (by linarith)
    refine ((t1.add t2).sub t3).congr' fun C => ?_
    have e1 : C.av (C.tr (Z C) - pd 0 (Z C)) = rc (C.vh 0) * pd 1 (C.av (Z C)) +
        rc (C.vh 1) * pd 2 (C.av (Z C)) := by
      have : C.tr (Z C) - pd 0 (Z C) = rc (C.vh 0) * pd 1 (Z C) + rc (C.vh 1) * pd 2 (Z C) +
          rc (const C.ν * C.ee 0) * pd 3 (Z C) := by rw [Config.tr_eq]; ring
      rw [this, Config.av_add, Config.av_add, Config.av_slow_mul (Config.slow_vh 0),
        Config.av_slow_mul (Config.slow_vh 1), Config.av_slow_mul Config.slow_νe,
        Config.av_pd3 (h.perZ C), Config.pd_av, Config.pd_av]
      ring
    have e2 : C.av (Config.sgp C.sigma * C.dd 0 (C.lp (A C)) - rc (lift 0 C.sigP) * pd 3 (pd 3 (pd 3 (A C)))) =
        Config.sgp C.sigma * (const ((C.ν⁻¹ : ℝ) : ℂ) ^ 3 * pd 1 (C.slap (C.av (A C)))) := by
      rw [Config.av_sub, Config.av_slow_mul (hslow _), Config.av_slow_mul (hslow _),
        Config.av_pd3 (((h.perA C).pd 3).pd 3), Config.av_dd (h.perA C).lp, Config.av_lp (h.perA C)]
      change Config.sgp C.sigma * (_ * pd 1 _) - _ = _
      have : pd 1 (const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * C.slap (C.av (A C)) : Prof) =
          const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * pd 1 (C.slap (C.av (A C))) := by
        rw [← map_pow, pd_mul, pd_const, mul_zero, add_zero]
      rw [this]; ring
    have hν := Config.ν_mul_inv4 (C := C)
    have e3 : ∀ i, pd i (const ((C.ν : ℝ) : ℂ) ^ 2 * C.av (Z C) : Prof) =
        const ((C.ν : ℝ) : ℂ) ^ 2 * pd i (C.av (Z C)) := fun i => by
      rw [← map_pow, pd_mul, pd_const, mul_zero, add_zero]
    simp only [Config.nav, Config.PZ, e3]
    rw [Config.av_sub, e1, e2]
    linear_combination (Config.sgp C.sigma * const ((C.ν⁻¹ : ℝ) : ℂ) * pd 1 (C.slap (C.av (A C)))) *
      (const ((C.ν : ℝ) : ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) + 1) * hν

/-- The part of the average of the quadratic terms which comes from `𝒬`. -/
def Config.dQ (C : Config k) (F K : Prof) : Prof :=
  pd 2 (pd 1 (C.av (C.QQ 0 0 F K))) + pd 2 (pd 2 (C.av (C.QQ 0 1 F K))) -
    pd 1 (pd 1 (C.av (C.QQ 1 0 F K))) - pd 1 (pd 2 (C.av (C.QQ 1 1 F K)))

/-- The part of the average of a bracket. -/
def Config.dB (C : Config k) (F K : Prof) : Prof :=
  pd 2 (C.av (C.dd 0 F * K)) - pd 1 (C.av (C.dd 1 F * K))

theorem nav_brk {C : Config k} {F K : Prof} (hF : PerT C.P F) (hK : PerT C.P K) :
    C.nav (C.brk F K) = const ((C.ν : ℝ) : ℂ) * C.dB F K := by
  have hν := Config.ν_mul_inv4 (C := C)
  rw [Config.nav, Config.av_brk hF hK, Config.dB]
  linear_combination const ((C.ν : ℝ) : ℂ) * (pd 2 (C.av (C.dd 0 F * K)) - pd 1 (C.av (C.dd 1 F * K))) * hν

theorem nav_brk_lp {C : Config k} {F K : Prof} (hF : PerT C.P F) (hK : PerT C.P K) :
    C.nav (C.brk F (C.lp K) + C.brk K (C.lp F)) = C.dQ F K := by
  have hν := Config.ν_mul_inv4 (C := C)
  rw [Config.nav, Config.av_brk_lp hF hK, Config.dQ]
  linear_combination (pd 2 (pd 1 (C.av (C.QQ 0 0 F K))) + pd 2 (pd 2 (C.av (C.QQ 0 1 F K))) -
    pd 1 (pd 1 (C.av (C.QQ 1 0 F K))) - pd 1 (pd 2 (C.av (C.QQ 1 1 F K)))) *
    (const ((C.ν : ℝ) : ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) + 1) * hν

theorem nav_sub {C : Config k} (F K : Prof) : C.nav (F - K) = C.nav F - C.nav K := by
  rw [Config.nav, Config.av_sub, mul_sub]; rfl

theorem isO_dQ {F K : Fam k 4 ℂ} (hF : ∀ c, IsO (fr4 J1 1) (fun C => C.dd c (F C)) (Wt a ww))
    (hK : ∀ c, IsO (fr4 J1 1) (fun C => C.dd c (K C)) (Wt b ww)) :
    IsO (fr4 J1 1) (fun C => C.dQ (F C) (K C)) (Wt (a + b) wpw) := by
  have h := fun c i => (isO_QQ hF hK (ς'' := wpw) wle_ww_mul_ww c i).av timeW_wpw.thInd
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  exact ((((h 0 0).pdz h1).pdz h2).add (((h 0 1).pdz h2).pdz h2)).sub (((h 1 0).pdz h1).pdz h1) |>.sub
    (((h 1 1).pdz h2).pdz h1)

/-- **The average of the quadratic terms.** -/
theorem InX.nav_quad (h : InX a A Z) (h' : InX b A' Z') (C : Config k) :
    C.nav (C.QZ (A C) (Z C) (A' C) (Z' C) + C.QZ (A' C) (Z' C) (A C) (Z C)) =
      const ((C.Γ : ℝ) : ℂ) * (rc (cutz 1 (3 / 2)) * (C.dQ (C.Bo (Z C)) (C.Bo (Z' C)) - C.dQ (A C) (A' C) -
        const ((C.ν : ℝ) : ℂ) * (C.dB (C.Bo (Z C)) (C.Ef (Z' C)) + C.dB (C.Bo (Z' C)) (C.Ef (Z C))))) := by
  set Φ := C.Bo (Z C) with hΦ
  set Φ' := C.Bo (Z' C) with hΦ'
  set χ : Prof := rc (cutz 1 (3 / 2)) with hχ
  have hχs : Slow χ := Slow.rc (slow_cutz _ _)
  have hχz : SupZ (3 / 2) χ := (supZ_cutz (by norm_num) (by norm_num)).ofReal
  have pΦ : PerT C.P Φ := (h.perZ C).Bo
  have pΦ' : PerT C.P Φ' := (h'.perZ C).Bo
  -- the sum of the brackets
  set T : Prof := C.brk Φ (Z' C) + C.brk Φ' (Z C) - (C.brk (A C) (C.lp (A' C)) + C.brk (A' C) (C.lp (A C)))
    with hT
  have hTz : SupZ 1 T := (((h'.supZ C).brk_right _).add ((h.supZ C).brk_right _)).sub
    (((h.supA C).brk_left _).add ((h'.supA C).brk_left _))
  have hχT : χ * T = T := by
    ext p
    by_cases hp : 1 < |p 1| ∨ 1 < |p 2|
    · rw [coe_mul, Pi.mul_apply, hTz.apply hp, mul_zero]
    · rw [not_or, not_lt, not_lt] at hp
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
      have hx : |x| ≤ 1 := hp.1
      have hy : |y| ≤ 1 := hp.2
      change ((cut 1 (3 / 2) x * cut 1 (3 / 2) y : ℝ) : ℂ) * _ = _
      rw [cut_eq_one (by norm_num) (by norm_num) hx, cut_eq_one (by norm_num) (by norm_num) hy]
      simp
  -- the slow errors do not contribute
  have hEs : ∀ F W : Prof, PerT C.P W → SupZ 1 W → χ * C.brk F (C.Es W) = 0 := by
    intro F W hW hW'
    refine hχz.mul_van (r := 2) (fun p h1 h2 => ?_) (by norm_num)
    have hv : VanIn 2 (C.Es W) := fun p h1 h2 => Config.Es_eq_zero hW hW' h1 h2
    have := ((hv.dd C 1).mul_left (C.dd 0 F)).add ((hv.dd C 0).mul_left (-C.dd 1 F))
    have h3 := this p h1 h2
    have e : C.brk F (C.Es W) = C.dd 0 F * C.dd 1 (C.Es W) + -C.dd 1 F * C.dd 0 (C.Es W) := by
      rw [Config.brk_eq]; ring
    rw [e]; exact h3
  have l1 := Config.lp_Bo (h.perZ C)
  have l2 := Config.lp_Bo (h'.perZ C)
  have hT2 : χ * T = χ * ((C.brk Φ (C.lp Φ') + C.brk Φ' (C.lp Φ)) -
      (C.brk (A C) (C.lp (A' C)) + C.brk (A' C) (C.lp (A C))) - C.brk Φ (C.Ef (Z' C)) -
      C.brk Φ' (C.Ef (Z C))) := by
    have e1 := hEs Φ (Z' C) (h'.perZ C) (h'.supZ C)
    have e2 := hEs Φ' (Z C) (h.perZ C) (h.supZ C)
    rw [hT, hΦ, hΦ', l1, l2]
    simp only [Config.brk_add_right]
    rw [← hΦ, ← hΦ']
    linear_combination -e1 - e2
  have hnavχ : ∀ F, C.nav (χ * F) = χ * C.nav F := fun F => by
    rw [Config.nav, Config.av_slow_mul hχs, Config.nav]; ring
  have e0 : C.QZ (A C) (Z C) (A' C) (Z' C) + C.QZ (A' C) (Z' C) (A C) (Z C) =
      const ((C.Γ : ℝ) : ℂ) * T := by rw [Config.QZ, Config.QZ, hT]; ring
  have hnavc : ∀ (c : ℂ) F, C.nav (const c * F) = const c * C.nav F := fun c F => by
    rw [Config.nav, Config.av_const_mul, Config.nav]; ring
  have pE : PerT C.P (C.Ef (Z C)) := ((h.perZ C).Xi _).lr
  have pE' : PerT C.P (C.Ef (Z' C)) := ((h'.perZ C).Xi _).lr
  rw [e0, hnavc, ← hχT, hT2, hnavχ, nav_sub, nav_sub, nav_sub, nav_brk_lp pΦ pΦ',
    nav_brk_lp (h.perA C) (h'.perA C), nav_brk pΦ pE', nav_brk pΦ' pE]
  ring

/-- **Lemma 6.5**, the quadratic terms. -/
theorem InX.gainQ (h : InX a A Z) (h' : InX b A' Z') :
    InY (a + b - 1) (fun C => C.QA (Z C) (A' C) + C.QA (Z' C) (A C))
      (fun C => C.QZ (A C) (Z C) (A' C) (Z' C) + C.QZ (A' C) (Z' C) (A C) (Z C)) := by
  have hq := qq_ge k
  have hc : ∀ {P : ℝ} (c : ℂ), PerT P (const c : Prof) := fun c => (Slow.const _).perT
  refine ⟨fun C => ?_, fun C => ?_, fun C => ?_, fun C => ?_, ?_, ?_, ?_⟩
  · exact ((hc _).mul ((h.perZ C).Bo.brk (h'.perA C))).add ((hc _).mul ((h'.perZ C).Bo.brk (h.perA C)))
  · exact ((hc _).mul (((h.perZ C).Bo.brk (h'.perZ C)).sub ((h.perA C).brk (h'.perA C).lp))).add
      ((hc _).mul (((h'.perZ C).Bo.brk (h.perZ C)).sub ((h'.perA C).brk (h.perA C).lp)))
  · exact (((h'.supA C).brk_right _).mul_left _).add (((h.supA C).brk_right _).mul_left _)
  · exact ((((h'.supZ C).brk_right _).sub ((h.supA C).brk_left _)).mul_left _).add
      ((((h.supZ C).brk_right _).sub ((h'.supA C).brk_left _)).mul_left _)
  · exact (h.brkBo h'.clA).add ((h'.brkBo h.clA).of_eq (by ring))
  · have k1 := ((h.clA.brk (s := 0) ev_J1_sub (h'.clA.lp (s := 0) ev_J1_sub) (ς'' := wpw) wle_ww_mul_ww
      (d := a + b - 201) (by omega)).Γ_mul (d := a + b - 1) (by linarith))
    have k2 := ((h'.clA.brk (s := 0) ev_J1_sub (h.clA.lp (s := 0) ev_J1_sub) (ς'' := wpw) wle_ww_mul_ww
      (d := a + b - 201) (by omega)).Γ_mul (d := a + b - 1) (by linarith))
    refine (((h.brkBo h'.clZ).sub k1).add (((h'.brkBo h.clZ).of_eq (by ring)).sub k2)).congr' fun C => ?_
    rw [Config.QZ, Config.QZ]; ring
  · -- the averages
    have hJ' : (qq k : ℤ) * 6 ≤ JJ k := by
      rw [JJ_eq]; push_cast
      have : (0 : ℤ) ≤ (qq k : ℤ) * k := by positivity
      linarith
    have q1 := isO_dQ h.ddBo h'.ddBo
    have q2 := isO_dQ (fun c => h.clA.dd (s := 0) ev_J1_sub c) fun c => h'.clA.dd (s := 0) ev_J1_sub c
    have hB : ∀ {a b : ℤ} {A Z A' Z' : Fam k 4 ℂ}, InX a A Z → InX b A' Z' →
        IsO (fr4 J1 1) (fun C => C.dB (C.Bo (Z C)) (C.Ef (Z' C))) (Wt (a + b - JJ k) wpw) := by
      intro a b A Z A' Z' h h'
      have m := fun c => ((h.ddBo c).mul_wt (h'.clZ.Ef (s := 0) ev_J1_sub timeW_ww.thInd)
        (ς'' := wpw) wle_ww_mul_ww (d := a + b - JJ k) (by linarith)).av timeW_wpw.thInd
      exact ((m 0).pdz (i := 2) (by decide)).sub ((m 1).pdz (i := 1) (by decide))
    have q3 := ((hB h h').add ((hB h' h).of_eq (by ring))).ν_mul (d := a + b) (by omega)
    refine ((((isO_cutz (J := J1) (s := 1) 1 (3 / 2)).ofReal (𝕜 := ℂ)).coef_mul ((q1.sub q2).sub q3)
      (d := a + b) (by linarith)).Γ_mul (d := a + b - 1 + 210) (by linarith)).congr' fun C => ?_
    exact (h.nav_quad h' C).symm

end Classes

end MHD
