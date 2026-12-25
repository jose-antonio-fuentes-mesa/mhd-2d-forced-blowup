/-
Section 9.6 of the paper: the strain matrix of the new pump, (9.12) and (9.13).
-/
import Mhd.Final.StrainW

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### Derivatives along the axis `x = 0` -/

theorem hasDerivAt_org (F : SF3 ℂ) (t : ℝ) : HasDerivAt (fun t => F (org t)) (pd 0 F (org t)) t := by
  have h1 : HasDerivAt org (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [org] using hasDerivAt_id' t
    · simpa [org] using hasDerivAt_const t (0 : ℝ)
    · simpa [org] using hasDerivAt_const t (0 : ℝ)
  exact (F.differentiableAt (org t)).hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_orgR (F : SF3 ℝ) (t : ℝ) : HasDerivAt (fun t => F (org t)) (pd 0 F (org t)) t := by
  have h1 : HasDerivAt org (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [org] using hasDerivAt_id' t
    · simpa [org] using hasDerivAt_const t (0 : ℝ)
    · simpa [org] using hasDerivAt_const t (0 : ℝ)
  exact (F.differentiableAt (org t)).hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_P0 (F : Prof) (t : ℝ) : HasDerivAt (fun t => F (P0 t)) (pd 0 F (P0 t)) t := by
  have h1 : HasDerivAt P0 (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [P0] using hasDerivAt_id' t
    · simpa [P0] using hasDerivAt_const t (0 : ℝ)
    · simpa [P0] using hasDerivAt_const t (0 : ℝ)
    · simpa [P0] using hasDerivAt_const t (0 : ℝ)
  exact (F.differentiableAt (P0 t)).hasFDerivAt.comp_hasDerivAt t h1

theorem P0_mem {J : Config k → Set ℝ} {s : ℕ} {C : Config k} {t : ℝ} (ht : t ∈ J C) : P0 t ∈ (fr4 J s).R C :=
  ⟨ht, by change |(0 : ℝ)| < 4; norm_num, by change |(0 : ℝ)| < 4; norm_num⟩

theorem ev_P0 {F : Fam k 4 ℂ} {a : ℤ} (h : IsO (fr4 J2 185) F (Wt a one1)) :
    ∀ᶠ C in ev k, ∀ t ∈ J2 C, ‖F C (P0 t)‖ ≤ C.Λ ^ (a + 1) / 4 := by
  obtain ⟨N, hN⟩ := h []
  filter_upwards [hN, ev_LN (k := k) N] with C h1 h2 t ht
  have h3 := h1 (P0 t) (P0_mem ht)
  rw [wcost_nil, one_mul, Wt_one] at h3
  have hz := Λz_pos C a
  calc ‖F C (P0 t)‖ ≤ C.L ^ N * C.Λ ^ a := h3
    _ ≤ C.Λ / 4 * C.Λ ^ a := mul_le_mul_of_nonneg_right h2 hz.le
    _ = _ := by rw [Λz_add, zpow_one]; ring

theorem ev_P0' {F : Fam k 4 ℂ} {a : ℤ} (h : IsO (fr4 J2 185) F (Wt a one1)) :
    ∃ N : ℕ, ∀ᶠ C in ev k, ∀ t ∈ J2 C, ‖pd 0 (F C) (P0 t)‖ ≤ C.pw 185 * C.L ^ N * C.Λ ^ a := by
  obtain ⟨N, hN⟩ := h [0]
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C h1 t ht
  have h3 := h1 (P0 t) (P0_mem ht)
  rw [wcost_cons, wcost_nil, mul_one, Wt_one, fr4_cost_zero, ← C.pw_eq] at h3
  exact h3

/-- The window of times of the new pump. -/
def Wn (C : Config k) : Set ℝ := Icc (C.tf - 2 / C.gr) (C.tf - 1 / C.gr)

/-- The times of the new pump. -/
theorem ev_Wn : ∀ᶠ C : Config k in ev k, ∀ t ∈ Wn C, t ∈ J2 C ∧ t < C.tf - 1 / (2 * C.gr) ∧ C.etw t = 1 ∧
    Real.exp (-2) ≤ C.rhoT t ∧ C.rhoT t ≤ Real.exp (-1) := by
  filter_upwards [ev_gr (k := k)] with C hg t ht
  have hgr := C.gr_pos
  have e1 : 4 / C.gr = 4 * (1 / C.gr) := by ring
  have e3 : 2 / C.gr = 2 * (1 / C.gr) := by ring
  have e4 : 1 / (2 * C.gr) = (1 / 2) * (1 / C.gr) := by field_simp
  have hi : 0 < 1 / C.gr := by positivity
  have e5 : C.tf = C.tB + C.del := rfl
  obtain ⟨h1, -, h3⟩ := hg
  obtain ⟨t1, t2⟩ := ht
  have hc : C.gr * (1 / C.gr) = 1 := by field_simp
  refine ⟨⟨by linarith, by linarith⟩, by linarith, C.etw_one (by linarith), ?_, ?_⟩
  · rw [C.rhoT_apply]
    refine Real.exp_le_exp.2 ?_
    have : C.gr * (-(2 * (1 / C.gr))) ≤ C.gr * (t - C.tf) := mul_le_mul_of_nonneg_left (by linarith) hgr.le
    linarith
  · rw [C.rhoT_apply]
    refine Real.exp_le_exp.2 ?_
    have : C.gr * (t - C.tf) ≤ C.gr * (-(1 / C.gr)) := mul_le_mul_of_nonneg_left (by linarith) hgr.le
    linarith

namespace LayerData

variable (D : LayerData k)

/-- The correction `𝗏` at the origin. -/
theorem ev_vv : ∀ᶠ C in ev k, ∀ t ∈ J2 C, t < C.tf - 1 / (2 * C.gr) → ∀ w : List (Fin 3), w.length ≤ 3 →
    ‖pdw w (D.vv C) (org t)‖ ≤ 1 := by
  obtain ⟨q1, -, -, q4, -, -⟩ := ints k
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have he : -(R₂ k : ℤ) + qq k * (3 : ℕ) ≤ -1 := by rw [q4]; push_cast; nlinarith
  filter_upwards [D.isO_vv.boundB he] with C h t ht h2 w hw
  have hL := C.L_pos
  have hp : org t ∈ (frB (qq k)).R C := by
    refine ⟨⟨?_, h2⟩, ?_, ?_⟩
    · have := (tOn_lt C)
      change C.τ 0 ≤ t
      linarith [ht.1, this.1, this.2.2]
    · change |(0 : ℝ)| < _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| < _; rw [abs_zero]; positivity
  refine (h w hw (org t) hp).trans ?_
  rw [neg_add_cancel, zpow_zero]; norm_num

/-- The second derivatives of the final stream function at the origin. -/
theorem dxx_phif (C : Config k) (i j : Fin 2) {t : ℝ} (ht : t ∈ J2 C) (h2 : t < C.tf - 1 / (2 * C.gr)) :
    pd (xi i) (pd (xi j) (D.phif C)) (org t) = ((C.Γ : ℝ) : ℂ) * D.Hs C i j (P0 t) +
      pd (xi i) (pd (xi j) (D.vv C)) (org t) := by
  have h3 := (D.before_off (C := C) (p := org t) h2).1
  have h4 := (D_congr_of_eventuallyEq (D_congr_of_eventuallyEq h3 (Pi.single (xi j) (1 : ℝ))) (Pi.single (xi i) (1 : ℝ))).eq_of_nhds
  change pd (xi i) (pd (xi j) (D.phif C)) (org t) = pd (xi i) (pd (xi j) (D.phi1 C + D.vv C)) (org t) at h4
  rw [h4, map_add, map_add, coe_add, Pi.add_apply, D.dxx_phi1 C i j ht]

theorem dtxx_phif (C : Config k) (i j : Fin 2) {t : ℝ} (ht : t ∈ J2 C) (h2 : t < C.tf - 1 / (2 * C.gr)) :
    pd 0 (pd (xi i) (pd (xi j) (D.phif C))) (org t) = ((C.Γ : ℝ) : ℂ) * pd 0 (D.Hs C i j) (P0 t) +
      pd 0 (pd (xi i) (pd (xi j) (D.vv C))) (org t) := by
  have h3 := hasDerivAt_org (pd (xi i) (pd (xi j) (D.phif C))) t
  have h4 := ((hasDerivAt_P0 (D.Hs C i j) t).const_mul ((C.Γ : ℝ) : ℂ)).add
    (hasDerivAt_org (pd (xi i) (pd (xi j) (D.vv C))) t)
  refine h3.unique (h4.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht, isOpen_Iio.mem_nhds h2] with s hs hs2
  exact D.dxx_phif C i j hs hs2

/-- The main term of the strain. -/
theorem ev_Hs11 : ∀ᶠ C in ev k, ∀ t ∈ Wn C, |(D.Hs C 1 1 (P0 t)).re - 2 * C.k0 ^ 2 * C.r * C.rhoT t| ≤ (C.pw 31)⁻¹ / 4 := by
  obtain ⟨c₂, _, hm⟩ := ev_mode (k := k)
  filter_upwards [ev_P0 D.isO_Hs_main, ev_Wn (k := k), hm] with C h1 h2 h3 t ht
  obtain ⟨tJ, -, e1, -, -⟩ := h2 t ht
  have h4 := h1 t tJ
  have hU := Uw_P0 C h3.2.2.2 C.one_le_L t
  have hw : C.wP (P0 t) = ((C.rhoT t : ℝ) : ℂ) := by
    change ((C.etw t * C.rhoT t : ℝ) : ℂ) = _
    rw [e1, one_mul]
  have e : (D.Hs C 1 1 + const ((C.k0 ^ 2 : ℝ) : ℂ) * (Uw C + SF.conj (Uw C)) * C.wP : Prof) (P0 t) =
      D.Hs C 1 1 (P0 t) - ((2 * C.k0 ^ 2 * C.r * C.rhoT t : ℝ) : ℂ) := by
    change D.Hs C 1 1 (P0 t) + ((C.k0 ^ 2 : ℝ) : ℂ) * (Uw C (P0 t) + (starRingEnd ℂ) (Uw C (P0 t))) * C.wP (P0 t) = _
    rw [hU, hw, Complex.conj_ofReal]; push_cast; ring
  rw [e] at h4
  have h5 := (Complex.abs_re_le_norm _).trans h4
  rw [Complex.sub_re, Complex.ofReal_re] at h5
  have e6 : C.Λ ^ ((-32 : ℤ) + 1) = (C.pw 31)⁻¹ :=
    ((C.pw_inv_z 31).trans (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num))).symm
  rwa [e6] at h5

end LayerData

end MHD
