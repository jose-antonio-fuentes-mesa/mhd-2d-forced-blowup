/-
Lemma 8.4 of the paper: the solution of the linearised equation for the components with wavenumber
different from zero, except the resonant one.
-/
import Mhd.Stage2.LineSolver

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### The cut-off on both sides -/

theorem chcC_near_right {L θ : ℝ} (h : -(L - 1) < θ) : ⇑(chcC L) =ᶠ[𝓝 θ] ⇑(kpl L) := by
  filter_upwards [Ioi_mem_nhds h] with u hu
  change ((chic L u : ℝ) : ℂ) = kpl L u
  rw [chic_apply, kpl_apply, stF_one (x := L + u) (by linarith [mem_Ioi.1 hu]), mul_one]

theorem chcC_cr (L : ℝ) : cr (chcC L) = chcC L := by
  ext θ
  change (starRingEnd ℂ) ((chic L (-θ) : ℝ) : ℂ) = ((chic L θ : ℝ) : ℂ)
  rw [Complex.conj_ofReal, chic_neg]

theorem gcut_congr {χ χ' : SF ℝ ℂ} (y : SF ℝ ℂ) {θ : ℝ} (h : ⇑χ =ᶠ[𝓝 θ] ⇑χ') :
    gcut χ y θ = gcut χ' y θ := by
  have e1 := D_congr_of_eventuallyEq h (1 : ℝ)
  have e2 := (D_congr_of_eventuallyEq e1 (1 : ℝ)).eq_of_nhds
  have e1' : d1 χ θ = d1 χ' θ := e1.eq_of_nhds
  have e2' : d1 (d1 χ) θ = d1 (d1 χ') θ := e2
  change 2 * d1 χ θ * d1 y θ + d1 (d1 χ) θ * y θ = 2 * d1 χ' θ * d1 y θ + d1 (d1 χ') θ * y θ
  rw [e1', e2']

theorem cr_apply (f : SF ℝ ℂ) (θ : ℝ) : cr f θ = (starRingEnd ℂ) (f (-θ)) := rfl

theorem cr_cr (f : SF ℝ ℂ) : cr (cr f) = f := by
  ext θ; rw [cr_apply, cr_apply, Complex.conj_conj, neg_neg]

/-- On the left the cut-off is the reflection of the one-sided cut-off. -/
theorem gcut_left {L θ : ℝ} (h : θ < L - 1) (y : SF ℝ ℂ) :
    gcut (chcC L) y θ = gcut (cr (kpl L)) y θ := by
  have h1 : gcut (chcC L) y = cr (gcut (chcC L) (cr y)) := by rw [← gcut_cr, chcC_cr, cr_cr]
  have h2 : gcut (cr (kpl L)) y = cr (gcut (kpl L) (cr y)) := by rw [← gcut_cr, cr_cr]
  rw [h1, h2, cr_apply, cr_apply, gcut_congr _ (chcC_near_right (by linarith))]

/-- A primitive vanishes where the integrand does. -/
theorem prim3_zero {F : Prof} {a t x y θ : ℝ} (h : ∀ s ∈ uIoc a θ, F ![t, x, y, s] = 0) :
    prim 3 a F ![t, x, y, θ] = 0 := by
  rw [prim_apply]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ?_)
  have e : Function.update (![t, x, y, θ] : Pt 4) 3 s = ![t, x, y, s] := by
    ext i; fin_cases i <;> simp
  rw [e]; exact h s hs

section NonResonant

variable {j ℓ : ℕ} {b : ℤ} {s : Fam k 4 ℂ}

/-- The bounds of the two primitives. -/
theorem isO_Gpm {F : Fam k 4 ℂ} (hF : IsO F2 F (Wt b one1)) (hv : ∀ᶠ C in ev k, Van3 C (F C)) (j ℓ : ℕ) :
    IsO F2 (fun C => Gp (C.al (ℓ : ℤ)) (mup C j ℓ) (F C)) (Wt b one1) ∧
      IsO F2 (fun C => Gm (C.al (ℓ : ℤ)) (mup C j ℓ) (F C)) (Wt b one1) := by
  constructor
  · exact ((hF.lift3_mul (UB_Jo j ℓ).cr hv).prim3 (by
      filter_upwards [hv] with C h using h.mul_left _) (-3))
  · exact ((hF.lift3_mul (UB_Jo j ℓ) hv).prim3 (by filter_upwards [hv] with C h using h.mul_left _) 3)

/-- **The cut-off error of `υ` is negligible.** -/
theorem negl_eps0_Up {F : Fam k 4 ℂ} (hF : IsO F2 F (Wt b one1)) (hv : ∀ᶠ C in ev k, Van3 C (F C))
    (hℓ : 1 ≤ ℓ) {d : ℤ}
    (hW : IsO F2 (fun C : Config k => (const (((2 * Fw (C.al (ℓ : ℤ)) (mup C j ℓ))⁻¹ : ℝ) : ℂ) : Prof))
      (Wt d one1)) :
    Negl (fun C => eps0 C.L (Up (C.al (ℓ : ℤ)) (mup C j ℓ) (F C))) := by
  have hkm : 0 ≤ kmax := kmin_pos.le.trans kmin_le_kmax
  obtain ⟨g1, g2⟩ := isO_Gpm hF hv j ℓ
  have hℓ0 : ((ℓ : ℤ)) ≠ 0 := by omega
  have hN : Negl (fun C : Config k => (lift 3 (gcut (kpl C.L) (Jo (C.al (ℓ : ℤ)) (mup C j ℓ))) : Prof)) :=
    negl_lift3 fun n m => negl_tail (K := ℓ * kmax) (by positivity) (al_ge hℓ0) (fun C => al_le C ℓ)
      (fun C θ hθ => Jo_tail _ _ hθ) n m
  have hN' : Negl (fun C : Config k => (lift 3 (cr (gcut (kpl C.L) (Jo (C.al (ℓ : ℤ)) (mup C j ℓ)))) : Prof)) :=
    negl_lift3 fun n m => by
      filter_upwards [negl_tail (k := k) (a := fun C => C.al (ℓ : ℤ)) (y := fun C => Jo (C.al (ℓ : ℤ)) (mup C j ℓ))
        (K := ℓ * kmax) (by positivity) (al_ge hℓ0) (fun C => al_le C ℓ)
        (fun C θ hθ => Jo_tail _ _ hθ) n m] with C hC θ
      rw [norm_itd_cr]; exact hC _
  refine (((hN.mul_right g1).sub (hN'.mul_right g2)).mul_left hW).congr ?_
  filter_upwards [hv, ev_const_le_L (k := k) 8] with C h1 hL p hp
  filter_upwards [(isOpen_J2 C).mem_nhds hp.1] with q hq
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  change t ∈ J2 C at hq
  rw [eps0_Up]
  set a := C.al (ℓ : ℤ)
  set μ' := mup C j ℓ
  -- the primitives vanish on one side
  have z1 : θ < -3 → Gp a μ' (F C) ![t, x, y, θ] = 0 := fun h => prim3_zero fun u hu => by
    rw [uIoc_of_ge h.le] at hu
    change _ * F C _ = 0
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · -- the end point: use continuity
      have hc : Tendsto (fun u : ℝ => F C ![t, x, y, u]) (𝓝[<] u) (𝓝 (F C ![t, x, y, u])) := by
        have hcont : Continuous fun u : ℝ => F C ![t, x, y, u] := by
          refine (F C).continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
          · exact continuous_id
        exact hcont.continuousWithinAt
      have h0 : F C ![t, x, y, u] = 0 := by
        refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w < u := hw
        exact (h1 t x y w hq (by rw [abs_of_neg (by linarith)]; linarith)).symm
      rw [h0, mul_zero]
    · rw [h1 t x y u hq (by rw [abs_of_neg (by linarith)]; linarith), mul_zero]
  have z2 : 3 < θ → Gm a μ' (F C) ![t, x, y, θ] = 0 := fun h => prim3_zero fun u hu => by
    rw [uIoc_of_le h.le] at hu
    change _ * F C _ = 0
    rw [h1 t x y u hq (by rw [abs_of_pos (by linarith [hu.1])]; exact hu.1), mul_zero]
  change const _ _ * (gcut (kpl C.L) (Jo a μ') θ * Gp a μ' (F C) _ - cr (gcut (kpl C.L) (Jo a μ')) θ * Gm a μ' (F C) _) =
    const _ _ * (gcut (chcC C.L) (Jo a μ') θ * Gp a μ' (F C) _ - gcut (chcC C.L) (cr (Jo a μ')) θ * Gm a μ' (F C) _)
  have e1 : gcut (kpl C.L) (Jo a μ') θ * Gp a μ' (F C) ![t, x, y, θ] =
      gcut (chcC C.L) (Jo a μ') θ * Gp a μ' (F C) ![t, x, y, θ] := by
    by_cases h : θ < -3
    · rw [z1 h, mul_zero, mul_zero]
    · rw [gcut_congr _ (chcC_near_right (by linarith [not_lt.1 h]))]
  have e2 : cr (gcut (kpl C.L) (Jo a μ')) θ * Gm a μ' (F C) ![t, x, y, θ] =
      gcut (chcC C.L) (cr (Jo a μ')) θ * Gm a μ' (F C) ![t, x, y, θ] := by
    by_cases h : 3 < θ
    · rw [z2 h, mul_zero, mul_zero]
    · rw [gcut_left (by linarith [not_lt.1 h]), gcut_cr]
  rw [e1, e2]

/-- The stream function on the line gives the periodic inverse. -/
theorem negl_inv {a : Config k → ℝ} (ha : ∀ C, c1 ≤ a C) {υ ζ : Fam k 4 ℂ} (hζ : ∀ C, SupT 5 (ζ C))
    (h : ∀ᶠ C in ev k, pd 3 (pd 3 (υ C)) = const ((a C ^ 2 : ℝ) : ℂ) * υ C + ζ C)
    (hN : Negl (fun C => eps0 C.L (υ C))) :
    Negl (fun C => C.Dp (a C) (per C.P (ζ C)) - per C.P (lift 3 (chcC C.L) * υ C)) := by
  have h1 : Negl (fun C => -C.Dp (a C) (per C.P (eps0 C.L (υ C)))) := fun n =>
    (((hN n).per' (Eventually.of_forall fun C => perOK_L C (supT_eps0 _ _)) thInd_one).Dp thInd_one ha).neg
  refine h1.congr ?_
  filter_upwards [h, ev_const_le_L (k := k) 6] with C hC hL p _
  rw [Dp_per (c1_pos.trans_le (ha C)) hL (hζ C) hC]
  exact Eventually.of_forall fun q => by
    change -(_ : ℂ) = _ - _ - _
    ring

/-- **Lemma 8.4, the non resonant components**: `|ℓ| ≥ 2` or `j ≥ 2`.  The exponent `d` is the cost of
the inverse of the Wronskian. -/
theorem solver_nonresonant (hs : LineSrc b s) (hℓ : 1 ≤ ℓ) {d : ℤ} (hd : d ≤ 32) (hd0 : 0 ≤ d)
    (hW0 : ∀ᶠ C in ev k, Fw (C.al (ℓ : ℤ)) (mup C j ℓ) ≠ 0)
    (hW : IsO F2 (fun C : Config k => (const (((2 * Fw (C.al (ℓ : ℤ)) (mup C j ℓ))⁻¹ : ℝ) : ℂ) : Prof))
      (Wt d one1)) :
    ∃ ζ υ s₁ : Fam k 4 ℂ, LineOut j ℓ b (b + d) s ζ υ s₁ := by
  have hℓ0 : ((ℓ : ℤ)) ≠ 0 := by omega
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  -- the right-hand side
  set F : Fam k 4 ℂ := fun C => const (-Complex.I * (((C.al (ℓ : ℤ))⁻¹ : ℝ) : ℂ)) * (lift 3 (Di (mup C j ℓ)) * s C)
    with hFdef
  have hcst : IsO F2 (fun C : Config k => (const (-Complex.I * (((C.al (ℓ : ℤ))⁻¹ : ℝ) : ℂ)) : Prof)) (Wt 0 one1) := by
    refine isO_const_wt ⟨1, ?_⟩
    filter_upwards [ev_const_le_L (k := k) c1⁻¹] with C hC
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (al_pos hℓ0 C)), zpow_zero, mul_one, pow_one]
    exact (inv_anti₀ c1_pos (al_ge hℓ0 C)).trans hC
  have hF : IsO F2 F (Wt b one1) := hcst.coef_mul (hs.cl.lift3_mul (UB_Di j ℓ) hs.van3) (by linarith)
  have hFv : ∀ᶠ C in ev k, Van3 C (F C) := by
    filter_upwards [hs.van3] with C h using (h.mul_left _).mul_left _
  have hFK : ∀ᶠ C in ev k, VanK C (F C) := by
    filter_upwards [hs.van] with C h using (h.mul_left _).mul_left _
  obtain ⟨g1, g2⟩ := isO_Gpm hF hFv j ℓ
  set ζ : Fam k 4 ℂ := fun C => Zt (C.al (ℓ : ℤ)) (mup C j ℓ) (F C) with hζ
  set υ : Fam k 4 ℂ := fun C => Up (C.al (ℓ : ℤ)) (mup C j ℓ) (F C) with hυ
  have hVz : ∀ (C : Config k) (G : Prof), SupT 5 (lift 3 (Vp (mup C j ℓ)) * G : Prof) := fun C G t x y θ h => by
    change Vp (mup C j ℓ) θ * G _ = 0
    rw [Vp_zero (Or.inr (by linarith))]; ring
  have hVK : ∀ (C : Config k) (G : Prof), VanK C (lift 3 (Vp (mup C j ℓ)) * G : Prof) := fun C G t x y θ _ h => by
    change Vp (mup C j ℓ) θ * G _ = 0
    rw [Vp_zero (by rcases h with h | h; exacts [Or.inl h.le, Or.inr h.le])]; ring
  have hFT : ∀ C, SupT 5 (F C) := fun C => ((hs.supT C).mul_left _).mul_left _
  have hFZ : ∀ C, SupZ (1 / 4) (F C) := fun C => ((hs.supZ C).mul_left _).mul_left _
  have hζT : ∀ C, SupT 5 (ζ C) := fun C => (hFT C).sub (hVz C _)
  have hUZ : ∀ C, SupZ (1 / 4) (υ C) := fun C =>
    ((((((hFZ C).mul_left _).prim3 _).mul_left _).sub ((((hFZ C).mul_left _).prim3 _).mul_left _)).mul_left _)
  have hζZ : ∀ C, SupZ (1 / 4) (ζ C) := fun C => (hFZ C).sub ((hUZ C).mul_left _)
  have hζK : ∀ᶠ C in ev k, VanK C (ζ C) := by
    filter_upwards [hFK] with C h
    have h1 := h.add ((hVK C (-υ C)))
    have e : ζ C = F C + lift 3 (Vp (mup C j ℓ)) * -υ C := by
      change F C - _ * υ C = _; ring
    rw [e]; exact h1
  have hζO : IsO F2 ζ (Wt (b + d) one1) := by
    have v1 := ((isO_V_mul (UB_Jo j ℓ) (UB_Vp j ℓ)).coef_mul g1 (d := b) (by linarith)).sub
      ((isO_V_mul (UB_Jo j ℓ).cr (UB_Vp j ℓ)).coef_mul g2 (d := b) (by linarith))
    refine ((hF.up (by linarith)).sub (hW.coef_mul v1 (d := b + d) (by linarith))).congr' fun C => ?_
    change F C - const _ * _ = F C - _ * (const _ * _)
    rw [map_mul, map_mul]; ring
  set s₁ : Fam k 4 ℂ := fun C => const ((C.Γ⁻¹ : ℝ) : ℂ) * pd 0 (ζ C) with hs₁
  refine ⟨ζ, υ, s₁, hζT, hζZ, hζK, hζO, ?_, ?_, fun C => ((hζT C).pd 0).mul_left _,
    fun C => ((hζZ C).pd 0).mul_left _, ?_, ?_⟩
  · refine negl_inv (al_ge hℓ0) hζT ?_ (negl_eps0_Up hF hFv hℓ hW)
    filter_upwards [hW0] with C hC using Up_ode' hC
  · filter_upwards [hs.van, ev_const_le_L (k := k) 8] with C h1 hL t x y θ ht
    have ha := al_pos hℓ0 C
    have hik : C.ik ℓ = Complex.I * ((C.al (ℓ : ℤ) : ℝ) : ℂ) := by
      rw [Config.ik, al_nat]; push_cast; ring
    have hjh : (((j : ℝ) * C.hr : ℝ) : ℂ) = ((C.al (ℓ : ℤ) : ℝ) : ℂ) * ((mup C j ℓ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [al_nat, mup, Config.hr]; field_simp
    have hv0 : ((d1 W0 θ : ℝ) : ℂ) = -((vW θ : ℝ) : ℂ) := by rw [vW_apply]; push_cast; ring
    have haC : ((C.al (ℓ : ℤ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    change _ + _ * (const _ _ * (Di (mup C j ℓ) θ * s C _) - Vp (mup C j ℓ) θ * υ C _) - _ * υ C _ = _ +
      ((C.Γ⁻¹ : ℝ) : ℂ) * pd 0 (ζ C) _
    rw [const_apply, hik, hjh, hv0]
    by_cases hθ : 2 ≤ |θ|
    · have e1 := den_mul_Di (μ := mup C j ℓ) hθ
      have e2 : Vp (mup C j ℓ) θ = ((vW θ : ℝ) : ℂ) * Di (mup C j ℓ) θ :=
        congrArg (fun F : SF ℝ ℂ => F θ) (Vp_eq_Di _)
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [e2]
      push_cast
      have haa : ((C.al (ℓ : ℤ) : ℝ) : ℂ) * ((C.al (ℓ : ℤ) : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ haC
      set A := ((C.al (ℓ : ℤ) : ℝ) : ℂ)
      set m := ((mup C j ℓ : ℝ) : ℂ)
      set U := ((U0 θ : ℝ) : ℂ)
      set D := Di (mup C j ℓ) θ
      set S := s C ![t, x, y, θ]
      set Y := υ C ![t, x, y, θ]
      set v := ((vW θ : ℝ) : ℂ)
      have e3 : (A * m + Complex.I * A * U) = Complex.I * A * (U - Complex.I * m) := by
        linear_combination (A * m) * hI
      rw [e3]
      linear_combination (-(Complex.I * Complex.I) * (A * A⁻¹) * S - Complex.I * A * v * Y) * e1 -
        (A * A⁻¹ * S) * hI + S * haa
    · have h2 : |θ| < 2 := not_le.1 hθ
      have hs0 : s C ![t, x, y, θ] = 0 := vanK_all hL (hs.supT C) (hs.supZ C) h1 ht (Or.inl h2)
      rw [hs0, Vp_zero (Or.inl h2.le), vW_zero (Or.inl h2.le)]
      push_cast; ring
  · filter_upwards [hζK] with C h using (h.pd 0).mul_left _
  · have h1 : IsO F2 (fun C => pd 0 (ζ C)) (Wt (b + d + 150) one1) := hζO.pd0 (by push_cast; linarith)
    refine h1.const_wt (a := -200) ⟨0, Eventually.of_forall fun C => ?_⟩ (by linarith)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 C.Γ_pos), pow_zero, one_mul, C.Γ_eq]
    exact le_of_eq ((C.inv_pow_eq 200).trans
      (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num : (-((200 : ℕ) : ℤ)) = -200)))

end NonResonant

end MHD
