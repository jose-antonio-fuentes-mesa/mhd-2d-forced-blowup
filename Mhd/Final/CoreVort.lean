/-
Section 9.3 of the paper, (9.4)-(9.7), and Section 9.6: the vorticity in the new core is constant.
-/
import Mhd.Final.Core

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem lap_loc {f g : SF3 ℂ} {p : Pt 3} (h : ⇑f =ᶠ[𝓝 p] ⇑g) : ⇑(lap f) =ᶠ[𝓝 p] ⇑(lap g) := by
  have d : ∀ {f g : SF3 ℂ} (_ : ⇑f =ᶠ[𝓝 p] ⇑g) (i : Fin 3), ⇑(pd i f) =ᶠ[𝓝 p] ⇑(pd i g) :=
    fun h i => D_congr_of_eventuallyEq h _
  filter_upwards [d (d h 1) 1, d (d h 2) 2] with q a b
  rw [lap, lap, coe_add, coe_add, Pi.add_apply, Pi.add_apply, a, b]

theorem lap_const_mul (c : ℂ) (F : SF3 ℂ) : lap (const c * F) = const c * lap F := by
  have h : ∀ (i : Fin 3) (G : SF3 ℂ), pd i (const c * G) = const c * pd i G := fun i G => by
    rw [pd_mul, pd_const]; ring
  rw [lap, lap, h, h, h, h]; ring

theorem lap_subC (a b : SF3 ℂ) : lap (a - b) = lap a - lap b := by simp only [lap, map_sub]; ring

namespace LayerData

variable (D : LayerData k)

/-- (9.4), for the profiles: in the core there is no magnetic field, and the waves have no vorticity. -/
theorem core_prof : ∀ᶠ C in ev k, ∀ P : Pt 4, P 0 ∈ J2 C → |P 1| < 1 / 2 → |P 2| < 1 / 2 → |P 3| < 2 →
    D.AA C P = 0 ∧ C.lp (D.Phi C) P = 1 + D.Er C P := by
  filter_upwards [D.wx_t.vA, D.wx_t.vN, ev_const_le_L (k := k) 6] with C vA vN hL P h0 h1 h2 h3
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases P
  change t ∈ J2 C at h0
  change |x| < 1 / 2 at h1
  change |y| < 1 / 2 at h2
  change |θ| < 2 at h3
  have hK : InK C t x y θ := ⟨h0, h1, h2, by linarith⟩
  obtain ⟨n1, n2, n3⟩ := D.near_2 (C := C) (p := ![t, x, y, θ]) h0.1
  constructor
  · rw [n2.eq_of_nhds, Config.Ev_eq (D.wx_t.supA C), SF.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coe_mul, Pi.mul_apply, vA i t x y θ hK, zero_mul]
  · have z1 : C.Ev C.wP (D.Zt C) ![t, x, y, θ] = 1 := by
      rw [Config.Ev_eq (D.wx_t.supZ C), SF.sum_apply, Finset.sum_eq_single 0]
      · have h4 : (D.Zw C).co 0 = 0 := D.h2.cl.supZ C 0 fun h => by
          have h5 := (D.h2.pj 0 h).1
          change 1 ≤ 0 at h5
          omega
        have h6 : (D.Zt C).co 0 = D.Z C := by rw [Zt, Fm.co_add, h4, co_io_zero, add_zero]
        have h7 : C.wP ^ (0 : ℕ × ℤ).1 * C.Eph (0 : ℕ × ℤ).2 = 1 := by
          change C.wP ^ 0 * C.Eph 0 = 1
          rw [pow_zero, Config.Eph_zero, one_mul]
        rw [h6, h7, mul_one]
        exact (D.h1.core C t x y θ ⟨h0.1.le, hK.2⟩).2.1 h3
      · intro i _ hi
        rw [coe_mul, Pi.mul_apply, vN i hi t x y θ hK (Or.inl h3), zero_mul]
      · intro h; exact absurd (Finset.mem_insert_self _ _) h
    have z2 : C.Ev C.wP (C.EsF (D.Zt C)) ![t, x, y, θ] = 0 := by
      have hs : Fm.Sup (insert 0 D.I) (C.EsF (D.Zt C)) := (D.wx_t.supZ C).cmap _
      rw [Config.Ev_eq hs, SF.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h4 : (C.EsF (D.Zt C)).co i ![t, x, y, θ] = 0 := by
        rw [Config.co_EsF, Config.Esl]
        split_ifs
        · exact (Config.Es_eq_zero (D.wx_t.perZ C i) (D.wx_t.zZ C i) (p := ![t, x, y, θ])
            (lt_trans h1 (by norm_num)) (lt_trans h2 (by norm_num))).eq_of_nhds
        · rfl
      rw [coe_mul, Pi.mul_apply, h4, zero_mul]
    rw [(Config.ev_lp n1).eq_of_nhds, ← Config.Ev_LF C.dd_wP, LF_BF_Zt, map_add, map_add, coe_add, Pi.add_apply,
      coe_add, Pi.add_apply, z1, z2, add_zero, n3.eq_of_nhds]

/-- (9.4): in the new core `ψ̃⁽¹⁾ = 0` and `Δφ̃⁽¹⁾ = Γ(1 + E^♯)`. -/
theorem core_phi1 : ∀ᶠ C in ev k, ∀ p ∈ Rc C, D.psi1 C p = 0 ∧
    lap (D.phi1 C) p = (C.Γ : ℂ) * (1 + C.sh (D.Er C) p) := by
  filter_upwards [D.core_prof, core_geom (k := k)] with C h1 h2 p hp
  obtain ⟨g1, g2, g3⟩ := h2 p hp
  obtain ⟨a, b⟩ := h1 (fun i => C.gsh i p) hp.1 g1 g2 g3
  constructor
  · change ((C.ampl : ℝ) : ℂ) * D.AA C (fun i => C.gsh i p) = 0
    rw [a, mul_zero]
  · have e : lap (D.phi1 C) = const ((C.Γ : ℝ) : ℂ) * C.sh (C.lp (D.Phi C)) := by
      rw [phi1, lap_const_mul, Config.lap_sh, ← C.ampl_mul]
      have : (const ((C.ampl * C.lam ^ 2 : ℝ) : ℂ) : SF3 ℂ) = const ((C.ampl : ℝ) : ℂ) * const ((C.lam : ℝ) : ℂ) ^ 2 := by
        rw [← map_pow, ← map_mul]; push_cast; rfl
      rw [this]; ring
    rw [e]
    change ((C.Γ : ℝ) : ℂ) * C.lp (D.Phi C) (fun i => C.gsh i p) = _
    rw [b]; rfl

/-- The correction, in the new core. -/
theorem core_vc {C : Config k} {p : Pt 3} (h : ∀ a : Fin 2, |C.gz a p| < 2) :
    lap (D.vc C) p = (C.Γ : ℂ) * C.sh (D.Er C) p := by
  have o0 : IsOpen {q : Pt 3 | |C.gz 0 q| < 2} := isOpen_lt (C.gz 0).continuous.abs continuous_const
  have o1 : IsOpen {q : Pt 3 | |C.gz 1 q| < 2} := isOpen_lt (C.gz 1).continuous.abs continuous_const
  have e : ⇑(D.vc C) =ᶠ[𝓝 p] ⇑(const ((C.Γ : ℝ) : ℂ) * newt (C.sh (D.Er C)) : SF3 ℂ) := by
    filter_upwards [o0.mem_nhds (h 0), o1.mem_nhds (h 1)] with q h0 h1
    have h2 : C.sh (rc chi2) q = 1 := by
      change ((chi2 (fun i => C.gsh i q) : ℝ) : ℂ) = 1
      rw [chi2_eq_one (le_of_lt h0) (le_of_lt h1), Complex.ofReal_one]
    rw [vc, coe_mul, Pi.mul_apply, h2, one_mul]
  rw [(lap_loc e).eq_of_nhds, lap_const_mul, lap_newt (D.sz_Er C).supX]; rfl

/-- (9.6): `Δφ̃⁽²⁾ = Γ` in the new core. -/
theorem core_phi2 : ∀ᶠ C in ev k, ∀ p ∈ Rc C, lap (D.phi2 C) p = C.Γ := by
  filter_upwards [D.core_phi1, core_geom (k := k)] with C h1 h2 p hp
  obtain ⟨g1, g2, -⟩ := h2 p hp
  have h3 := D.core_vc (C := C) (p := p) fun a => by
    fin_cases a
    · exact lt_trans g1 (by norm_num)
    · exact lt_trans g2 (by norm_num)
  rw [phi2, lap_subC, coe_sub, Pi.sub_apply, (h1 p hp).2, h3]; ring

theorem lap_Mol (ε : ℝ) (R : ℕ) (F : SF3 ℂ) : lap (Mol ε R F) = Mol ε R (lap F) := by
  rw [lap, lap, pd_Mol, pd_Mol, pd_Mol, pd_Mol, map_add]

/-- The new core of the pump: `Δφ̃ = Γ` and `ψ̃ = 0`. -/
theorem core_final : ∀ᶠ C in ev k, ∀ p : Pt 3, p 0 ∈ Icc (C.tf - 2 / C.gr) (C.tf - 1 / C.gr) →
    |p 1| ≤ C.lam⁻¹ → |p 2| ≤ C.lam⁻¹ → lap (D.phif C) p = C.Γ ∧ D.psif C p = 0 := by
  filter_upwards [D.core_phi2, D.core_phi1, ev_radM (k := k), ev_gr (k := k)] with C h1 h2 hr hg p ht hx hy
  have hgr := C.gr_pos
  have hl := inv_pos.2 C.lam_pos
  obtain ⟨r1, -, r3⟩ := hr
  rw [← C.lam_eq] at r1
  have hR : 1 ≤ R₂ k := by rw [R₂_eq]; have := qq_ge k; nlinarith
  have e1 : 4 / C.gr = 2 / C.gr + 2 / C.gr := by ring
  have e2 : 1 / (4 * C.gr) = (1 / 4) * (1 / C.gr) := by field_simp
  have e3 : 2 / C.gr = 2 * (1 / C.gr) := by ring
  have e4 : 1 / (2 * C.gr) = (1 / 2) * (1 / C.gr) := by field_simp
  have hi : 0 < 1 / C.gr := by positivity
  have e5 : C.tf = C.tB + C.del := rfl
  have hg1 := hg.1
  have key : ∀ q : Pt 3, (∀ i, |q i - p i| ≤ radM C) → q ∈ Rc C ∧ q 0 < C.tf - 1 / (2 * C.gr) := by
    intro q hq
    have a0 := abs_le.1 (hq 0)
    have b1 : |q 1| ≤ |p 1| + |q 1 - p 1| := by
      have := abs_add_le (p 1) (q 1 - p 1)
      rwa [add_sub_cancel] at this
    have b2 : |q 2| ≤ |p 2| + |q 2 - p 2| := by
      have := abs_add_le (p 2) (q 2 - p 2)
      rwa [add_sub_cancel] at this
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · linarith [ht.1, a0.1]
    · linarith [ht.2, a0.2]
    · linarith [hq 1]
    · linarith [hq 2]
    · linarith [ht.2, a0.2]
  constructor
  · rw [phif, lap_Mol]
    refine Mol_local (epsM_pos (qq k) C) hR fun q hq => ?_
    obtain ⟨q1, q2⟩ := key q hq
    have e : ⇑(D.Gf C) =ᶠ[𝓝 q] ⇑(D.phi2 C) := by
      filter_upwards [etf_near q2] with y hy
      rw [Gf, coe_mul, Pi.mul_apply, hy, coe_one, Pi.one_apply, one_mul]
    rw [(lap_loc e).eq_of_nhds, h1 q q1]
  · have q1 := (key p fun i => by rw [sub_self, abs_zero]; exact radM_nonneg C).1
    rw [psif, coe_mul, Pi.mul_apply, (h2 p q1).1, mul_zero]

end LayerData

end MHD
