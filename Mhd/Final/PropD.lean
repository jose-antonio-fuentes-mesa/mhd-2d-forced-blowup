/-
Section 9.7 of the paper: the property (d), the current of the new layer.
-/
import Mhd.Final.PropC

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- Pointwise bounds. -/
theorem IsO.ptw {𝕜 : Type*} [RCLike 𝕜] {F : Fam k 4 𝕜} {a : ℤ} (h : IsO F2 F (Wt a one1)) :
    ∀ᶠ C in ev k, ∀ p : Pt 4, p 0 ∈ J2 C → |p 1| < 4 → |p 2| < 4 → ‖F C p‖ ≤ C.Λ ^ (a + 1) / 4 := by
  obtain ⟨N, hN⟩ := h []
  filter_upwards [hN, ev_LN (k := k) N] with C h1 h2 p ht hx hy
  have h3 := h1 p ⟨ht, hx, hy⟩
  rw [wcost_nil, one_mul, Wt_one] at h3
  have hz := Λz_pos C a
  calc ‖F C p‖ ≤ C.L ^ N * C.Λ ^ a := h3
    _ ≤ C.Λ / 4 * C.Λ ^ a := mul_le_mul_of_nonneg_right h2 hz.le
    _ = _ := by rw [Λz_add, zpow_one]; ring

theorem isO_kap_sub : IsO F2 (fun C : Config k => C.kap - 1) (Wt (-149) one1) :=
  (isO_sub_frz (c := 1) ((isO_kap (s := 1)).mono_J ev_J1_sub le_rfl) fun C => by
    rw [Config.frz_kap, map_one]).congr' fun C => by rw [map_one]

namespace LayerData

variable (D : LayerData k)

/-- The second derivative of the target of the first stage, at the centre of the band of current. -/
theorem d33_A0 (C : Config k) (hL : 2 ≤ C.L) {t x y : ℝ} (ht : C.tB < t) (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) :
    pd 3 (pd 3 (D.A0 C)) ![t, x, y, 2 * C.L] = 1 := by
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have o0 : IsOpen {q : Pt 4 | C.tB < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  have o1 : IsOpen {q : Pt 4 | |q 1| < 1 / 2} := isOpen_lt (continuous_apply 1).abs continuous_const
  have o2 : IsOpen {q : Pt 4 | |q 2| < 1 / 2} := isOpen_lt (continuous_apply 2).abs continuous_const
  have o3 : IsOpen {q : Pt 4 | |q 3| < C.L - 1} := isOpen_lt (continuous_apply 3).abs continuous_const
  have e : ⇑(shT (const (2 * C.L)) (D.A0 C)) =ᶠ[𝓝 ![t, x, y, 0]] ⇑(rc (lift 3 phi0) : Prof) := by
    filter_upwards [o0.mem_nhds (show C.tB < t from ht), o1.mem_nhds (show |x| < 1 / 2 from hx),
      o2.mem_nhds (show |y| < 1 / 2 from hy), o3.mem_nhds (show |(0 : ℝ)| < C.L - 1 by rw [abs_zero]; linarith)]
      with q q0 q1 q2 q3
    obtain ⟨t', x', y', θ', rfl⟩ := pt4_cases q
    rw [shT_vec]
    change D.A0 C ![t', x', y', θ' + 2 * C.L] = ((phi0 θ' : ℝ) : ℂ)
    rw [D.val C t' x' y' θ' (le_of_lt q0) q3, chi1_eq_one (p := ![t', x', y', θ']) (le_of_lt q1) (le_of_lt q2), one_mul]
  have h4 := (D_congr_of_eventuallyEq (D_congr_of_eventuallyEq e (Pi.single 3 (1 : ℝ))) (Pi.single 3 (1 : ℝ))).eq_of_nhds
  change pd 3 (pd 3 (shT (const (2 * C.L)) (D.A0 C))) ![t, x, y, 0] = pd 3 (pd 3 (rc (lift 3 phi0) : Prof)) ![t, x, y, 0] at h4
  rw [pd_shT_ne _ _ h3, pd_shT_ne _ _ h3, shT_vec, pd_ofReal, pd_ofReal, pd_lift_self, pd_lift_self, d1_phi0, d1_U0] at h4
  change pd 3 (pd 3 (D.A0 C)) ![t, x, y, 0 + 2 * C.L] = ((W0 0 : ℝ) : ℂ) at h4
  rw [W0_one (by rw [abs_zero]; norm_num), zero_add, Complex.ofReal_one] at h4
  exact h4

/-- `𝓛A^b = 1 + O(Λ⁻¹)` at the centre of the band of current. -/
theorem lp_Ab : ∀ᶠ C in ev k, ∀ t x y : ℝ, t ∈ J2 C → |x| < 1 / 2 → |y| < 1 / 2 →
    ‖C.lp (D.A C) ![t, x, y, 2 * C.L] - 1‖ ≤ 3 / 4 := by
  have hx := D.h1.inX
  have a1 := (((hx.clA.wt_mono wle_ww_one).lr (s := 0) ev_J1_sub).of_eq (b := -1) (by norm_num)).toJ2
  have a2 := ((D.h1.near.wwToJ2).pdz (i := 3) (by decide)).pdz (i := 3) (by decide)
  have a3 := ((isO_kap_sub (k := k)).ofReal (𝕜 := ℂ)).coef_mul ((hx.clA.wwToJ2.pdz (i := 3) (by decide)).pdz (i := 3)
    (by decide)) (d := -1) (by norm_num)
  filter_upwards [a1.ptw, a2.ptw, a3.ptw] with C h1 h2 h3 t x y ht hx hy
  have x4 : |x| < 4 := by linarith
  have y4 : |y| < 4 := by linarith
  have b1 := h1 ![t, x, y, 2 * C.L] ht x4 y4
  have b2 := h2 ![t, x, y, 2 * C.L] ht x4 y4
  have b3 := h3 ![t, x, y, 2 * C.L] ht x4 y4
  rw [neg_add_cancel, zpow_zero] at b1 b2 b3
  have e0 := D.d33_A0 C C.hL ht.1 hx hy
  have e1 : pd 3 (pd 3 (D.A C - D.A0 C)) ![t, x, y, 2 * C.L] =
      pd 3 (pd 3 (D.A C)) ![t, x, y, 2 * C.L] - 1 := by
    rw [map_sub, map_sub, coe_sub, Pi.sub_apply, e0]
  rw [e1] at b2
  have e2 : (ofReal (C.kap - 1) * pd 3 (pd 3 (D.A C)) : Prof) ![t, x, y, 2 * C.L] =
      (rc C.kap : Prof) ![t, x, y, 2 * C.L] * pd 3 (pd 3 (D.A C)) ![t, x, y, 2 * C.L] -
        pd 3 (pd 3 (D.A C)) ![t, x, y, 2 * C.L] := by
    rw [map_sub, map_one, sub_mul, one_mul]; rfl
  rw [e2] at b3
  have e3 : C.lp (D.A C) ![t, x, y, 2 * C.L] - 1 = C.lr (D.A C) ![t, x, y, 2 * C.L] +
      ((rc C.kap : Prof) ![t, x, y, 2 * C.L] * pd 3 (pd 3 (D.A C)) ![t, x, y, 2 * C.L] -
        pd 3 (pd 3 (D.A C)) ![t, x, y, 2 * C.L]) + (pd 3 (pd 3 (D.A C)) ![t, x, y, 2 * C.L] - 1) := by
    rw [Config.lr, coe_sub, Pi.sub_apply, coe_mul, Pi.mul_apply]; ring
  rw [e3]
  refine (norm_add₃_le ..).trans ?_
  linarith

theorem At_zero (C : Config k) : (D.At C).co 0 = D.A C := by
  have h4 : (D.Aw C).co 0 = 0 := D.h2.cl.supA C 0 fun h => by
    have h5 := (D.h2.pj 0 h).1
    change 1 ≤ 0 at h5
    omega
  rw [At, Fm.co_add, h4, co_io_zero, add_zero]

theorem At_ne (C : Config k) {i : ℕ × ℤ} (h : i ≠ 0) : (D.At C).co i = (D.Aw C).co i := by
  rw [At, Fm.co_add, co_io_ne h, zero_add]

/-- The waves do not contribute to the current. -/
theorem lp_AA : ∀ᶠ C in ev k, ∀ P : Pt 4, P 0 ∈ J2 C → |P 1| < 4 → |P 2| < 4 →
    ‖C.lp (D.AA C) P - C.lp (D.A C) P‖ ≤ 1 / 8 := by
  have hw : ∀ᶠ C in ev k, ∀ i ∈ D.I, ∀ p : Pt 4, p 0 ∈ J2 C → |p 1| < 4 → |p 2| < 4 →
      ‖C.lpl i.2 ((D.Aw C).co i) p‖ ≤ C.Λ ^ ((-28 : ℤ) + 1) / 4 := by
    rw [Finset.eventually_all]
    intro i _
    refine (((D.h2.cl.clA i).up (b := -28) ?_).lpl i.2).ptw
    have := (ea_mem i.1).2
    rw [exX]; linarith
  filter_upwards [hw, ev_const_le_Λ (k := k) (8 * D.I.card)] with C h1 h2 P ht hx hy
  have n2 := (D.near_2 (C := C) (p := P) ht.1).2.1
  have hs : Fm.Sup (insert 0 D.I) (C.LF (D.At C)) := fun i hi => by
    rw [Config.co_LF, D.wx_t.supA C i hi, Config.lpl]; simp only [Config.dl_zero_fn, mul_zero, add_zero]
  have h0 : (0 : ℕ × ℤ) ∉ D.I := fun h => by
    have h5 := (D.h2.pj 0 h).1
    change 1 ≤ 0 at h5
    omega
  have hΛ := C.Λ_pos
  have w1 : ‖C.wP P‖ ≤ 1 := by
    change ‖((C.etw (P 0) * C.rhoT (P 0) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (C.etw_mem _).1, abs_of_pos (C.rhoT_pos _)]
    exact (mul_le_mul (C.etw_mem _).2 (C.rhoT_le ht.2.le) (C.rhoT_pos _).le zero_le_one).trans (one_mul _).le
  have e : C.lp (D.AA C) P - C.lp (D.A C) P = ∑ i ∈ D.I, C.lpl i.2 ((D.Aw C).co i) P * (C.wP P ^ i.1 * C.Eph i.2 P) := by
    rw [(Config.ev_lp n2).eq_of_nhds, ← Config.Ev_LF C.dd_wP, Config.Ev_eq hs, Finset.sum_insert h0, coe_add,
      Pi.add_apply, SF.sum_apply]
    have e1 : ((C.LF (D.At C)).co 0 * (C.wP ^ (0 : ℕ × ℤ).1 * C.Eph (0 : ℕ × ℤ).2)) P = C.lp (D.A C) P := by
      rw [Config.co_LF, D.At_zero]
      change C.lpl 0 (D.A C) P * (C.wP P ^ 0 * C.Eph 0 P) = _
      rw [Config.lpl_wave0, Config.Eph_zero, pow_zero, one_mul, coe_one, Pi.one_apply, mul_one]
    rw [e1, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Config.co_LF, D.At_ne C fun h => h0 (h ▸ hi)]; rfl
  rw [e]
  have h4 : C.Λ ^ ((-28 : ℤ) + 1) ≤ C.Λ⁻¹ := by
    rw [← zpow_neg_one]; exact Λz_le C (by norm_num)
  calc ‖∑ i ∈ D.I, C.lpl i.2 ((D.Aw C).co i) P * (C.wP P ^ i.1 * C.Eph i.2 P)‖ ≤ ∑ i ∈ D.I, C.Λ⁻¹ := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        rw [norm_mul, norm_mul, norm_pow, Config.norm_Eph, mul_one]
        have h5 : ‖C.wP P‖ ^ i.1 ≤ 1 := pow_le_one₀ (norm_nonneg _) w1
        have h6 := h1 i hi P ht hx hy
        have h7 : 0 < C.Λ⁻¹ := inv_pos.2 hΛ
        calc _ ≤ C.Λ⁻¹ * 1 := mul_le_mul (h6.trans (by linarith)) h5 (by positivity) h7.le
          _ = _ := mul_one _
    _ = D.I.card * C.Λ⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 8 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hΛ (by norm_num)]; linarith

/-- The point with `z = (ρ, 0)` and `θ = 2L`. -/
theorem exists_point : ∀ᶠ C : Config k in ev k, ∀ t ∈ J2 C, ∃ p : Pt 3, p 0 = t ∧ |C.gz 0 p| < 1 / 2 ∧ C.gz 1 p = 0 ∧
    C.gsh 3 p = 2 * C.L := by
  obtain ⟨N, hN⟩ := isO_YY_sub (k := k) (s := 0) 0 []
  filter_upwards [hN, ev_L_pow (k := k) 8 N, ev_L_pow (k := k) 16 1, ev_J1_sub (k := k)] with C h1 h2 h3 hJ t ht
  have hΛ := C.Λ_pos
  have hν := C.ν_pos
  have hL := C.L_pos
  have hc : Continuous fun ρ : ℝ => C.ν * C.YY 0 ![t, ρ, 0, 0] := by
    have h4 : Continuous fun ρ : ℝ => (![t, ρ, 0, 0] : Pt 4) := continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact continuous_const.mul ((C.YY 0).continuous.comp h4)
  have v0 : C.ν * C.YY 0 ![t, 0, 0, 0] = 0 := by rw [YY_zero, mul_zero]
  have v1 : 2 * C.L ≤ C.ν * C.YY 0 ![t, 1 / 4, 0, 0] := by
    have h5 := h1 ![t, 1 / 4, 0, 0] ⟨hJ (J2_sub C ht), by change |(1 / 4 : ℝ)| < 4; rw [abs_of_pos] <;> norm_num,
      by change |(0 : ℝ)| < 4; norm_num⟩
    rw [wcost_nil, one_mul, Wt_one, zpow_neg_one] at h5
    change |C.YY 0 ![t, 1 / 4, 0, 0] - 1 / 4| ≤ _ at h5
    have h6 : C.L ^ N * C.Λ⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hΛ (by norm_num)]; linarith
    have h7 : 1 / 8 ≤ C.YY 0 ![t, 1 / 4, 0, 0] := by linarith [(abs_le.1 (h5.trans h6)).1]
    have h8 : 16 * C.L ≤ C.ν := by rw [pow_one] at h3; exact h3.trans (Λ_le_ν C)
    calc 2 * C.L = (16 * C.L) * (1 / 8) := by ring
      _ ≤ C.ν * C.YY 0 ![t, 1 / 4, 0, 0] := mul_le_mul h8 h7 (by norm_num) hν.le
  obtain ⟨ρ, hρ, hv⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 4 by norm_num) hc.continuousOn
    (show 2 * C.L ∈ Icc (C.ν * C.YY 0 ![t, 0, 0, 0]) (C.ν * C.YY 0 ![t, 1 / 4, 0, 0]) from ⟨by rw [v0]; linarith, v1⟩)
  have hcΛ : C.Λ * C.Λ⁻¹ = 1 := mul_inv_cancel₀ hΛ.ne'
  have hd := C.lin.det t
  have g0 : C.gz 0 ![t, C.Λ⁻¹ * (C.Ψ 0 0 t * ρ), C.Λ⁻¹ * (C.Ψ 1 0 t * ρ)] = ρ := by
    change C.Λ * (C.Ψ 1 1 t * (C.Λ⁻¹ * (C.Ψ 0 0 t * ρ)) + -C.Ψ 0 1 t * (C.Λ⁻¹ * (C.Ψ 1 0 t * ρ))) = ρ
    linear_combination (C.Ψ 1 1 t * C.Ψ 0 0 t - C.Ψ 0 1 t * C.Ψ 1 0 t) * ρ * hcΛ + ρ * hd
  have g1 : C.gz 1 ![t, C.Λ⁻¹ * (C.Ψ 0 0 t * ρ), C.Λ⁻¹ * (C.Ψ 1 0 t * ρ)] = 0 := by
    change C.Λ * (-C.Ψ 1 0 t * (C.Λ⁻¹ * (C.Ψ 0 0 t * ρ)) + C.Ψ 0 0 t * (C.Λ⁻¹ * (C.Ψ 1 0 t * ρ))) = 0
    ring
  refine ⟨![t, C.Λ⁻¹ * (C.Ψ 0 0 t * ρ), C.Λ⁻¹ * (C.Ψ 1 0 t * ρ)], rfl, ?_, g1, ?_⟩
  · rw [g0, abs_of_nonneg hρ.1]; linarith [hρ.2]
  · have e2 : (fun i => C.gsl i ![t, C.Λ⁻¹ * (C.Ψ 0 0 t * ρ), C.Λ⁻¹ * (C.Ψ 1 0 t * ρ)]) = ![t, ρ, 0, 0] := by
      ext i
      fin_cases i
      · rfl
      · exact g0
      · exact g1
      · rfl
    change C.ν * C.YY 0 (fun i => C.gsl i _) = _
    rw [e2]; exact hv

/-- **Property (d)**: the current. -/
theorem current : ∀ᶠ C in ev k, ∀ t ∈ Wn C, ∃ p : Pt 3, p 0 = t ∧ ¬ InBall (1 / C.lam) p ∧
    C.L ≤ |lap (SF.re (D.psif C)) p| := by
  filter_upwards [D.lp_Ab, D.lp_AA, exists_point (k := k), ev_Wn (k := k), core_geom (k := k)] with C h1 h2 h3 hW hg t ht
  obtain ⟨tJ, t2, -, -, -⟩ := hW t ht
  obtain ⟨p, p0, p1, p2, p3⟩ := h3 t tJ
  have hl := inv_pos.2 C.lam_pos
  have hΓ := C.Γ_pos
  have hL := C.L_pos
  refine ⟨p, p0, fun hB => ?_, ?_⟩
  · -- the point is outside of the new core
    have hB' : p 1 ^ 2 + p 2 ^ 2 ≤ (1 / C.lam) ^ 2 := hB
    rw [one_div] at hB'
    have b1 : |p 1| ≤ C.lam⁻¹ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 2)]) hl.le
    have b2 : |p 2| ≤ C.lam⁻¹ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) hl.le
    have h4 := (hg p ⟨by rw [p0]; exact tJ, by linarith, by linarith⟩).2.2
    rw [p3, abs_of_pos (by linarith)] at h4
    linarith [C.hL]
  · have e0 : (fun i => C.gsh i p) = ![t, C.gz 0 p, C.gz 1 p, 2 * C.L] := by
      ext i
      fin_cases i
      · exact p0
      · rfl
      · rfl
      · exact p3
    have a1 := h1 t (C.gz 0 p) (C.gz 1 p) tJ p1 (by rw [p2, abs_zero]; norm_num)
    have a2 := h2 ![t, C.gz 0 p, C.gz 1 p, 2 * C.L] tJ (show |C.gz 0 p| < 4 by linarith)
      (show |C.gz 1 p| < 4 by rw [p2, abs_zero]; norm_num)
    have h : ∀ (l : Fin 3) (F : SF3 ℂ), pd l (SF.re F) = SF.re (pd l F) := fun l F => D_re _ _
    have e1 : lap (SF.re (D.psif C)) p = (lap (D.psif C) p).re := by
      rw [lap, h, h, h, h]; rfl
    have e2 : lap (D.psif C) p = ((C.Γ : ℝ) : ℂ) * C.lp (D.AA C) ![t, C.gz 0 p, C.gz 1 p, 2 * C.L] := by
      have b := (D.before_off (C := C) (p := p) (by rw [p0]; exact t2)).2
      have e : lap (D.psi1 C) = const ((C.Γ : ℝ) : ℂ) * C.sh (C.lp (D.AA C)) := by
        rw [psi1, lap_const_mul, Config.lap_sh, ← C.ampl_mul]
        have : (const ((C.ampl * C.lam ^ 2 : ℝ) : ℂ) : SF3 ℂ) = const ((C.ampl : ℝ) : ℂ) * const ((C.lam : ℝ) : ℂ) ^ 2 := by
          rw [← map_pow, ← map_mul]; push_cast; rfl
        rw [this]; ring
      rw [(lap_loc b).eq_of_nhds, e, ← e0]; rfl
    set z := C.lp (D.AA C) ![t, C.gz 0 p, C.gz 1 p, 2 * C.L]
    have a3 : ‖z - 1‖ ≤ 7 / 8 := by
      calc ‖z - 1‖ = ‖(z - C.lp (D.A C) ![t, C.gz 0 p, C.gz 1 p, 2 * C.L]) +
            (C.lp (D.A C) ![t, C.gz 0 p, C.gz 1 p, 2 * C.L] - 1)‖ := by congr 1; ring
        _ ≤ 1 / 8 + 3 / 4 := (norm_add_le _ _).trans (add_le_add a2 a1)
        _ = _ := by norm_num
    have a4 : 1 / 8 ≤ z.re := by
      have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans a3)).1
      rw [Complex.sub_re, Complex.one_re] at h5
      linarith
    have h6 : 8 * C.L ≤ C.Γ := by
      have h7 : C.Λ ≤ C.Γ := by rw [C.Γ_eq, ← C.pw_eq]; exact Λ_le_pw C (by norm_num)
      exact C.Λ_big.trans h7
    rw [e1, e2, Complex.re_ofReal_mul]
    refine le_trans ?_ (le_abs_self _)
    calc C.L = 8 * C.L * (1 / 8) := by ring
      _ ≤ C.Γ * z.re := mul_le_mul h6 a4 (by norm_num) hΓ.le

end LayerData

end MHD
