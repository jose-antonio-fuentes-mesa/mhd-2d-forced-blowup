/-
Lemma 9.1 of the paper: the forces of the layer before the waves.
-/
import Mhd.Final.PieceTwo

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- The times before the first pulse. -/
def Ja : Config k → Set ℝ := fun C => Ico (C.τ 0) (C.τ 1 - C.Λ⁻¹)
/-- The times between the switching on of the layer and that of the waves. -/
def Jb : Config k → Set ℝ := fun C => Ioo (C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹) (C.tB + (C.pw 182)⁻¹)

theorem Ja_sub (C : Config k) : Ja C ⊆ J1 C := fun t ht =>
  ⟨ht.1, by
    have h2 : t < C.τ 1 - C.Λ⁻¹ := ht.2
    have h3 := C.tB_lt_tb
    have h4 := C.invL_pos
    linarith [C.Λinv_pos, C.τ1_le_tB]⟩

theorem pw_inv_le_del (C : Config k) : (C.pw 182)⁻¹ ≤ C.del := by
  rw [C.del_pw]; exact inv_anti₀ (C.pw_pos _) (C.pw_le (by norm_num))

theorem Jb_sub (C : Config k) : Jb C ⊆ J1 C := fun t ht => by
  have h1 : C.τ 0 + 1 / (2 * C.L) + C.Λ⁻¹ < t := ht.1
  have h2 : t < C.tB + (C.pw 182)⁻¹ := ht.2
  have h3 : 0 < 1 / (2 * C.L) := by have := C.L_pos; positivity
  have h4 := pw_inv_le_del C
  have h5 := C.tf_lt_tb
  rw [Config.tf] at h5
  exact ⟨by linarith [C.Λinv_pos], by linarith⟩

section Bounds

variable {J : Config k → Set ℝ} {s : ℕ} {a b d : ℤ} {F K : Fam k 4 ℂ}

/-- During the pulses the weight `𝗉` is at most `LΛ`. -/
theorem wle_wpw : ∃ N : ℕ, ∀ᶠ C : Config k in ev k, ∀ p : Pt 4, wpw C p ≤ C.L ^ N * C.Λ := by
  refine ⟨1, ?_⟩
  filter_upwards [pf_le (k := k)] with C h p
  have h1 := C.wf_le_one (p 0)
  have h2 := C.wf_pos (p 0)
  have h3 := C.pf_pos (p 0)
  calc C.pf (p 0) * C.wf (p 0) ≤ C.pf (p 0) * 1 := by gcongr
    _ ≤ C.L ^ 1 * C.Λ := by rw [mul_one, pow_one]; exact h _

theorem IsO.wpw_one (h : IsO (fr4 J1 1) F (Wt a wpw)) : IsO (fr4 J1 1) F (Wt (a + 1) one1) := by
  obtain ⟨N, hN⟩ := wle_wpw (k := k)
  refine h.mono ⟨N, ?_⟩
  filter_upwards [hN] with C h1 p _
  have hz := Λz_pos C a
  rw [Wt_one, Wt, Λz_add, zpow_one]
  calc C.Λ ^ a * wpw C p ≤ C.Λ ^ a * (C.L ^ N * C.Λ) := by gcongr; exact h1 p
    _ = _ := by ring

theorem IsO.wp_one {𝕜 : Type*} [RCLike 𝕜] {F : Fam k 4 𝕜} (h : IsO (fr4 J1 1) F (Wt a wp)) :
    IsO (fr4 J1 1) F (Wt (a + 1) one1) := by
  refine h.mono ⟨1, ?_⟩
  filter_upwards [pf_le (k := k)] with C h1 p _
  have hz := Λz_pos C a
  rw [Wt_one, Wt, Λz_add, zpow_one, pow_one]
  calc C.Λ ^ a * wp C p ≤ C.Λ ^ a * (C.L * C.Λ) := by gcongr; exact h1 _
    _ = _ := by ring

theorem IsO.slap (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (h1 : IsO (fr4 J s) F (Wt a one1)) :
    IsO (fr4 J s) (fun C => C.slap (F C)) (Wt a one1) := by
  have g := fun a b : Fin 2 => (isO_gm (k := k) (s := s) hJ a b).ofReal (𝕜 := ℂ)
  have n1 : (1 : Fin 4) ≠ 0 := by decide
  have n2 : (2 : Fin 4) ≠ 0 := by decide
  have e2 : (const (2 : ℂ) : Prof) = 2 := map_ofNat const 2
  refine ((((g 0 0).coef_mul ((h1.pdz n1).pdz n1) (by linarith)).add
    (((isO_numeral (2 : ℂ)).coef_mul (g 0 1) (d := 0) (by norm_num)).coef_mul ((h1.pdz n2).pdz n1)
      (by linarith))).add ((g 1 1).coef_mul ((h1.pdz n2).pdz n2) (by linarith))).congr' fun C => ?_
  rw [e2]; rfl

/-- The Laplacian of a slow function. -/
theorem IsO.lp_slow (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (h : IsO (fr4 J s) F (Wt a one1)) (hF : ∀ C, Slow (F C)) :
    IsO (fr4 J s) (fun C => C.lp (F C)) (Wt (a + 2 - 2 * qq k) one1) := by
  have h3 := (h.slap hJ).νinv_mul (d := a + 1 - qq k) le_rfl
  have h4 := h3.νinv_mul (d := a + 2 - 2 * qq k) (by linarith)
  refine h4.congr' fun C => ?_
  rw [Config.lp_slow (hF C)]; ring

/-- The bracket of two slow functions. -/
theorem IsO.brk_slow (h : IsO (fr4 J s) F (Wt a one1)) (h' : IsO (fr4 J s) K (Wt b one1)) (hF : ∀ C, Slow (F C))
    (hK : ∀ C, Slow (K C)) (hd : a + b + 2 - 2 * qq k ≤ d) :
    IsO (fr4 J s) (fun C => C.brk (F C) (K C)) (Wt d one1) := by
  have d1 : ∀ c, IsO (fr4 J s) (fun C => C.dd c (F C)) (Wt (a + 1 - qq k) one1) := fun c =>
    ((h.pdz (zi_ne_zero c)).νinv_mul le_rfl).congr' fun C => (C.dd_slow (hF C) c).symm
  have d2 : ∀ c, IsO (fr4 J s) (fun C => C.dd c (K C)) (Wt (b + 1 - qq k) one1) := fun c =>
    ((h'.pdz (zi_ne_zero c)).νinv_mul le_rfl).congr' fun C => (C.dd_slow (hK C) c).symm
  refine (((d1 0).coef_mul (d2 1) (d := d) (by linarith)).sub
    ((d1 1).coef_mul (d2 0) (d := d) (by linarith))).congr' fun C => ?_
  rw [Config.brk_eq]

theorem IsO.brk_any (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) (h : IsO (fr4 J (s + 1)) F (Wt a one1))
    (h' : IsO (fr4 J (s + 1)) K (Wt b one1)) : IsO (fr4 J (s + 1)) (fun C => C.brk (F C) (K C)) (Wt (a + b) one1) :=
  h.brk hJ h' (ς'' := one1) wle_one_mul_one (by have := qq_ge k; omega)

end Bounds

/-! ### Before the first pulse -/

/-- The exponent of the weight before the first pulse. -/
def bq (k : ℕ) : ℤ := -((qq k ^ 2 - 1 : ℕ) : ℤ)

theorem bq_le (k : ℕ) : bq k + 1000 ≤ -(R₁ k : ℤ) := by
  obtain ⟨q1, q2, -⟩ := ints k
  have h := qq_eq k
  have h1 : 1 ≤ qq k ^ 2 := one_le_pow₀ (by omega)
  have e : ((qq k ^ 2 - 1 : ℕ) : ℤ) = (qq k : ℤ) ^ 2 - 1 := by push_cast [Nat.cast_sub h1]; ring
  have h2 : (qq k : ℤ) = 1000 * (k + 2) := by rw [h]; push_cast; ring
  rw [bq, e, q2]
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have h3 : (qq k : ℤ) ^ 2 = qq k * (1000 * (k + 2)) := by rw [sq]; nth_rewrite 2 [h2]; ring
  rw [h3]
  nlinarith

theorem IsO.toJa {F : Fam k 4 ℂ} {a : ℤ} (h : IsO (fr4 J1 1) F (Wt a ww)) :
    IsO (fr4 Ja 1) F (Wt (a + bq k) one1) := by
  have h1 : IsO (fr4 Ja 1) F (Wt a ww) := h.mono_J (Eventually.of_forall Ja_sub) le_rfl
  refine h1.mono (.of_le ?_)
  filter_upwards [ev_Lc (k := k)] with C hL p hp
  have hN := C.N_pos
  have h2 : p 0 < C.τ 1 - C.Λ⁻¹ := hp.1.2
  have h3 : C.wf (p 0) = C.wj 1 := C.wf_eq le_rfl (by omega) (Or.inl rfl) (by linarith [C.Λinv_pos])
  have h4 := C.wj_one_le hL hN
  rw [Wt_one, Wt, ww, h3, Λz_add, bq, ← C.inv_pow_eq]
  exact mul_le_mul_of_nonneg_left h4 (Λz_pos C a).le

theorem isO_etb4 {J : Config k → Set ℝ} : IsO (fr4 J 1) (fun C => (rc (lift 0 C.etb) : Prof)) (Wt 0 one1) := by
  have h1 : IsO (fr4 J 1) (fun C => (lift 0 C.etb : SF (Pt 4) ℝ)) (Wt 0 one1) := by
    choose B hB0 hB using exists_bound_stF
    refine isO_lift (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C 0).le) fun l => ⟨1, ?_⟩
    filter_upwards [ev_const_le_L (k := k) (B l)] with C h p _
    have hc : (fr4 J 1).cost C 0 = C.Λ := by change C.Λ ^ 1 = _; exact pow_one _
    rw [hc, Wt_one, zpow_zero, mul_one, pow_one]
    refine (abs_itd_stA hB C.Λ_pos.le _ 0 l (p 0)).trans ?_
    have := pow_pos C.Λ_pos l
    calc B l * C.Λ ^ l ≤ C.L * C.Λ ^ l := by gcongr
      _ = _ := mul_comm _ _
  exact h1.ofReal

namespace LayerData

variable (D : LayerData k)

/-- The stream function of the base flow. -/
theorem isO_Bo1 : IsO (fr4 J1 1) (fun C => C.Bo (D.Z C)) (Wt 210 ww) := by
  have h1 := D.h1.inX.clZ.NS (s := 0) ev_J1_sub timeW_ww.thInd
  have h2 := D.h1.inX.clM.Sl (s := 1) ev_J1_sub timeW_ww fun C => (D.h1.inX.supZ C).nav
  exact ((h1.up (by norm_num)).add (h2.of_eq (by norm_num))).congr' fun C => rfl

theorem ev_Ja : ∀ᶠ C : Config k in ev k, Ja C ⊆ C.Ia := by
  filter_upwards [ev_J1_sub (k := k)] with C h using (Ja_sub C).trans h
theorem ev_Jb : ∀ᶠ C : Config k in ev k, Jb C ⊆ C.Ia := by
  filter_upwards [ev_J1_sub (k := k)] with C h using (Jb_sub C).trans h

/-- **Lemma 9.1 before the first pulse.** -/
theorem fs_a : FS Ja (-(R₁ k : ℤ)) (-(qq k : ℤ)) (fun C => C.sh (C.FFp (D.Phi C) (D.AA C))) ∧
    FS Ja (-(R₁ k : ℤ)) ((qq k : ℤ) - 199) (fun C => C.sh (C.GGp (D.Phi C) (D.AA C))) := by
  have hb := bq_le k
  have hq := qq_ge k
  obtain ⟨-, -, -, -, -, q6⟩ := ints k
  have p1 := isO_etb4.coef_mul (D.isO_Bo1.toJa) (d := 210 + bq k) (by linarith)
  have p2 := isO_etb4.coef_mul (D.h1.inX.clA.toJa) (d := bq k) (by linarith)
  have l1 := p1.lp (s := 0) ev_Ja
  have l2 := p2.lp (s := 0) ev_Ja
  have G := isO_Γc (k := k) (𝓕 := fr4 Ja 1)
  have f1 := (((l1.tr (s := 0) ev_Ja (d := -(R₁ k : ℤ)) (by push_cast; linarith)).add
    (G.coef_mul (p1.brk_any (s := 0) ev_Ja l1) (d := -(R₁ k : ℤ)) (by linarith))).sub
    (G.coef_mul (p2.brk_any (s := 0) ev_Ja l2) (d := -(R₁ k : ℤ)) (by linarith)))
  have g1 := (p2.tr (s := 0) ev_Ja (d := -(R₁ k : ℤ)) (by push_cast; linarith)).add
    (G.coef_mul (p1.brk_any (s := 0) ev_Ja p2) (d := -(R₁ k : ℤ)) (by linarith))
  refine ⟨⟨_, fun _ => 0, f1.sh ev_Ja (by omega), isO_zero3, Eventually.of_forall fun C p hp => ?_⟩,
    ⟨_, fun _ => 0, g1.sh ev_Ja (by omega), isO_zero3, Eventually.of_forall fun C p hp => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := D.near_a (C := C) (p := fun i => C.gsh i p) hp.1.2
    refine (ev_sh (Config.ev_FFp (C := C) h1 h2)).trans (Eventually.of_forall fun q => ?_)
    rw [coe_add, Pi.add_apply]; exact (add_zero _).symm
  · obtain ⟨h1, h2, -⟩ := D.near_a (C := C) (p := fun i => C.gsh i p) hp.1.2
    refine (ev_sh (Config.ev_GGp (C := C) h1 h2)).trans (Eventually.of_forall fun q => ?_)
    rw [coe_add, Pi.add_apply]; exact (add_zero _).symm

/-! ### During the pulses -/

theorem isO_Aext : IsO (fr4 J1 1) (fun C : Config k => C.Aext C.sigma) (Wt ((qq k : ℤ) - 200) one1) := by
  have h1 : IsO (fr4 J1 1) (fun C : Config k => (const (((C.Γ⁻¹ * C.ν : ℝ)) : ℂ) : Prof)) (Wt ((qq k : ℤ) - 201) one1) := by
    have h2 : IsO (fr4 J1 1) (fun C : Config k => (const ((C.ν : ℝ) : ℂ) : Prof)) (Wt ((qq k : ℤ) - 1) one1) :=
      isO_const_wt ⟨0, Eventually.of_forall fun C => by
        have h := qq_ge k
        rw [pow_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg C.ν_pos.le, C.ν_eq, ← zpow_natCast]
        exact le_of_eq (by congr 1; omega)⟩
    refine (isO_Γinv.coef_mul h2 (by linarith)).congr' fun C => ?_
    rw [← map_mul]; congr 1; push_cast; ring
  have h3 := (isO_sigma (k := k) (J := J1)).wp_one.ofReal (𝕜 := ℂ)
  have h4 : IsO (fr4 J1 1) (fun _ : Config k => (rc (X 2 * chi2) : Prof)) (Wt 0 one1) :=
    ((isO_z (J := J1) (s := 1) (Or.inr rfl)).coef_mul isO_chi2 (d := 0) (by norm_num)).ofReal
  exact (((h1.coef_mul h3 (d := (qq k : ℤ) - 200) (by linarith)).coef_mul h4 (d := (qq k : ℤ) - 200)
    (by linarith)).neg).congr' fun C => rfl

/-- **Lemma 9.1 during the pulses.** -/
theorem fs_b : FS Jb (-(R₁ k : ℤ)) (-(qq k : ℤ)) (fun C => C.sh (C.FFp (D.Phi C) (D.AA C))) ∧
    FS Jb (-(R₁ k : ℤ)) ((qq k : ℤ) - 199) (fun C => C.sh (C.GGp (D.Phi C) (D.AA C))) := by
  have hq := qq_ge k
  obtain ⟨q1, -, -, -, q5, q6⟩ := ints k
  have hx := D.h1.inX
  have G := isO_Γc (k := k) (𝓕 := fr4 J1 1)
  have hJ : ∀ᶠ C : Config k in ev k, Jb C ⊆ J1 C := Eventually.of_forall Jb_sub
  -- the fast parts
  have r1 := D.h1.res.clA.wpw_one
  have r2 := D.h1.res.clZ.wpw_one
  have e0 := hx.clZ.Ef (s := 0) ev_J1_sub timeW_ww.thInd
  have e1 := (e0.wt_mono wle_ww_one).tr (s := 0) ev_J1_sub (d := -(R₁ k : ℤ)) (by push_cast; linarith)
  have e2 := (hx.brkBo e0).wpw_one
  have f1 := ((r2.of_eq (b := -(R₁ k : ℤ)) (by ring)).add (e1.add (e2.up (b := -(R₁ k : ℤ)) (by linarith))))
  -- the slow parts
  have a1 := isO_Aext (k := k)
  have a2 : ∀ C : Config k, Slow (C.Aext C.sigma) := fun C => C.slow_Aext _
  have s1 := (hx.clM.wt_mono wle_ww_one).Sl (s := 1) ev_J1_sub timeW_one fun C => (hx.supZ C).nav
  have s2 : ∀ C : Config k, Slow (C.Sl (C.nav (D.Z C))) := fun C => Config.slow_Sl _
  have s3 := isO_Es (J := J1) (s := 1) ev_J1_sub (fun C => hx.supZ C) (hx.clM.wt_mono wle_ww_one)
  have s4 : ∀ C : Config k, Slow (C.Es (D.Z C)) := fun C => Config.slow_Es (hx.perZ C)
  have a3 := a1.lp_slow ev_J1_sub a2
  have a4 : ∀ C : Config k, Slow (C.lp (C.Aext C.sigma)) := fun C => (a2 C).lp
  have g2 := (a1.tr (s := 0) ev_J1_sub (d := (qq k : ℤ) - 199) (by push_cast; linarith)).add
    (G.coef_mul (s1.brk_slow a1 s2 a2 (d := 12 - qq k) (by linarith)) (d := (qq k : ℤ) - 199) (by linarith))
  have f2 := ((s3.tr (s := 0) ev_J1_sub (d := -(qq k : ℤ)) (by push_cast; linarith)).add
    (G.coef_mul (s1.brk_slow s3 s2 s4 (d := -(qq k : ℤ) - 200) (by linarith)) (d := -(qq k : ℤ)) (by linarith))).sub
    (G.coef_mul (a1.brk_slow a3 a2 a4 (d := -(qq k : ℤ) - 200) (by linarith)) (d := -(qq k : ℤ)) (by linarith))
  have sG : ∀ C : Config k, Slow (C.tr (C.Aext C.sigma) + const ((C.Γ : ℝ) : ℂ) *
      C.brk (C.Sl (C.nav (D.Z C))) (C.Aext C.sigma)) := fun C =>
    (a2 C).tr.add ((Slow.const _).mul ((s2 C).brk (a2 C)))
  have sF : ∀ C : Config k, Slow (C.tr (C.Es (D.Z C)) + const ((C.Γ : ℝ) : ℂ) *
      C.brk (C.Sl (C.nav (D.Z C))) (C.Es (D.Z C)) - const ((C.Γ : ℝ) : ℂ) *
        C.brk (C.Aext C.sigma) (C.lp (C.Aext C.sigma))) := fun C => by
    rw [sub_eq_add_neg]
    exact ((s4 C).tr.add ((Slow.const _).mul ((s2 C).brk (s4 C)))).add
      ((Slow.const _).mul ((a2 C).brk (a4 C))).neg
  have F1 := (f1.mono_J (s' := 1) hJ le_rfl).sh ev_Jb (by omega)
  have F2 := (f2.mono_J (s' := 1) hJ le_rfl).sh_slow ev_Jb (c := 185) (by norm_num) (by norm_num) sF
  have G1 := ((r1.of_eq (b := -(R₁ k : ℤ)) (by ring)).mono_J (s' := 1) hJ le_rfl).sh ev_Jb (by omega)
  have G2 := (g2.mono_J (s' := 1) hJ le_rfl).sh_slow ev_Jb (c := 185) (by norm_num) (by norm_num) sG
  refine ⟨⟨_, _, F1, F2, Eventually.of_forall fun C p hp => ?_⟩,
    ⟨_, _, G1, G2, Eventually.of_forall fun C p hp => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := D.near_b (C := C) (p := fun i => C.gsh i p) hp.1.1 hp.1.2
    refine (ev_sh (Config.ev_FFp (C := C) h1 h2)).trans (Eventually.of_forall fun q => ?_)
    have e : C.FFp (C.Bo (D.Z C)) (D.A C + C.Aext C.sigma) = _ :=
      Config.residual_F (σ := C.sigma) (A := D.A C) (hx.perZ C) (hx.supZ C) (hx.supA C)
    rw [e, map_add]; rfl
  · obtain ⟨h1, h2, -⟩ := D.near_b (C := C) (p := fun i => C.gsh i p) hp.1.1 hp.1.2
    refine (ev_sh (Config.ev_GGp (C := C) h1 h2)).trans (Eventually.of_forall fun q => ?_)
    have e : C.GGp (C.Bo (D.Z C)) (D.A C + C.Aext C.sigma) = _ :=
      Config.residual_G (σ := C.sigma) (A := D.A C) (hx.supZ C)
    rw [e, map_add]; rfl

end LayerData

end MHD
