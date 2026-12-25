/-
Lemma 8.4 of the paper: the resonant component `j = ℓ = 1`.
-/
import Mhd.Stage2.At3

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The constant `-i/κ₀`. -/
def mik (C : Config k) : ℂ := -Complex.I * (((kap0 C.μ)⁻¹ : ℝ) : ℂ)

/-- The coefficient `\dot α`: the integral of `γ s/(h + iκ₀U₀)` divided by `ς`. -/
def adot (C : Config k) (s : Prof) : Prof :=
  const (sig C.μ)⁻¹ * at3 (prim 3 (-3) (lift 3 (const (mik C) * (gam C.μ * Di C.μ)) * s))

/-- The right-hand side `(s - \dot α ϖ)/(h + iκ₀U₀)`. -/
def fres (C : Config k) (s : Prof) : Prof :=
  const (mik C) * (lift 3 (Di C.μ) * (s - adot C s * lift 3 (vpi C.μ)))

/-- The primitive of `γ f`. -/
def Pres (C : Config k) (s : Prof) : Prof := prim 3 (-3) (lift 3 (gam C.μ) * fres C s)
/-- The primitive of `y f`, with `y` the second solution. -/
def Qres (C : Config k) (s : Prof) : Prof := prim 3 3 (lift 3 (chs C.μ) * fres C s)
/-- The coefficient `α = Γ ∫ \dot α dt`. -/
def alres (C : Config k) (s : Prof) : Prof := const ((C.Γ : ℝ) : ℂ) * prim 0 C.tB (adot C s)
/-- The regular part of the stream function. -/
def upres (C : Config k) (s : Prof) : Prof := lift 3 (chs C.μ) * Pres C s - lift 3 (gam C.μ) * Qres C s
/-- The regular part of the vorticity. -/
def ztres (C : Config k) (s : Prof) : Prof := fres C s - lift 3 (Vp C.μ) * upres C s
/-- The stream function. -/
def ures (C : Config k) (s : Prof) : Prof := alres C s * lift 3 (gam C.μ) + upres C s
/-- The vorticity. -/
def zres (C : Config k) (s : Prof) : Prof := alres C s * lift 3 (vpi C.μ) + ztres C s

theorem fres_apply (C : Config k) (s : Prof) (p : Pt 4) : fres C s p =
    mik C * (Di C.μ (p 3) * (s p - adot C s p * vpi C.μ (p 3))) := rfl

theorem zres_eq (C : Config k) (s : Prof) : zres C s = fres C s - lift 3 (Vp C.μ) * ures C s := by
  rw [zres, ztres, ures, vpi, map_neg, map_mul]; ring

theorem pd3_adot (C : Config k) (s : Prof) : pd 3 (adot C s) = 0 := by
  rw [adot, pd_mul, pd_const, pd3_at3]; ring

theorem pd3_alres (C : Config k) (s : Prof) : pd 3 (alres C s) = 0 := by
  rw [alres, pd_mul, pd_const, pd_prim_ne (by decide), pd3_adot]
  have : prim 0 C.tB (0 : Prof) = 0 := by
    ext p; rw [prim_apply]; simp
  rw [this]; ring

theorem pd0_alres (C : Config k) (s : Prof) : pd 0 (alres C s) = const ((C.Γ : ℝ) : ℂ) * adot C s := by
  rw [alres, pd_mul, pd_const, pd_prim_self]; ring

theorem pd3_ures (C : Config k) (s : Prof) : pd 3 (ures C s) =
    lift 3 (d1 (gam C.μ)) * (alres C s - Qres C s) + lift 3 (d1 (chs C.μ)) * Pres C s := by
  rw [ures, upres, map_add, map_sub, pd_mul, pd_mul, pd_mul, pd3_alres, Pres, Qres, pd_prim_self,
    pd_prim_self, pd_lift_self, pd_lift_self]
  ring

/-- **The equation for the stream function.** -/
theorem ures_ode {C : Config k} (hJ : Jo (kap0 C.μ) C.μ 0 ≠ 0) (s : Prof) :
    pd 3 (pd 3 (ures C s)) = const ((kap0 C.μ ^ 2 : ℝ) : ℂ) * ures C s + zres C s := by
  have hw : (lift 3 (d1 (chs C.μ)) * lift 3 (gam C.μ) - lift 3 (chs C.μ) * lift 3 (d1 (gam C.μ)) : Prof) = 1 := by
    ext p
    exact chs_wronskian hJ (p 3)
  have e : (lift 3 (qJ (kap0 C.μ) C.μ) : Prof) = const ((kap0 C.μ ^ 2 : ℝ) : ℂ) - lift 3 (Vp C.μ) := by
    rw [qJ, map_sub]; rfl
  have g2 : d1 (d1 (gam C.μ)) = qJ (kap0 C.μ) C.μ * gam C.μ := yn_ode _ _
  rw [pd3_ures, map_add, pd_mul, pd_mul, map_sub, pd3_alres, pd_lift_self, pd_lift_self, g2, chs_ode,
    map_mul, map_mul, Pres, Qres, pd_prim_self, pd_prim_self, zres_eq, ures, upres, Pres, Qres, e]
  linear_combination fres C s * hw

/-- The cut-off error. -/
theorem eps0_ures (C : Config k) (L : ℝ) (s : Prof) : eps0 L (ures C s) =
    lift 3 (gcut (chcC L) (gam C.μ)) * (alres C s - Qres C s) +
      lift 3 (gcut (chcC L) (chs C.μ)) * Pres C s := by
  have h : ∀ y : SF ℝ ℂ, (lift 3 (gcut (chcC L) y) : Prof) =
      const 2 * lift 3 (d1 (chcC L)) * lift 3 (d1 y) + lift 3 (d1 (d1 (chcC L))) * lift 3 y := fun y => by
    rw [gcut, map_add, map_mul, map_mul, map_mul]; rfl
  rw [eps0, pd3_ures, h, h, ures, upres]; ring

section Classes

variable {b : ℤ} {s : Fam k 4 ℂ}

theorem isO_mik {𝓕 : Frame k 4} : IsO 𝓕 (fun C : Config k => (const (mik C) : Prof)) (Wt 0 one1) := by
  refine isO_const_wt ⟨1, ?_⟩
  filter_upwards [ev_const_le_L (k := k) c1⁻¹] with C hC
  rw [mik, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (kap0_pos _)), zpow_zero, mul_one, pow_one]
  exact (inv_anti₀ c1_pos (kap0_mem C.μ).1).trans hC

theorem UB_mik : UB (fun C : Config k => const (mik C)) := by
  refine UB.const_of (B := c1⁻¹) (inv_pos.2 c1_pos).le (Eventually.of_forall fun C => ?_)
  rw [mik, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (kap0_pos _))]
  exact inv_anti₀ c1_pos (kap0_mem C.μ).1

theorem isO_adot (hs : LineSrc b s) : IsO F2 (fun C => adot C (s C)) (Wt (b + 16) one1) := by
  obtain ⟨c₂, hc₂, hm⟩ := ev_mode (k := k)
  have h1 : IsO F2 (fun C : Config k => (const (sig C.μ)⁻¹ : Prof)) (Wt 16 one1) := by
    refine isO_const_wt ⟨1, ?_⟩
    filter_upwards [hm, ev_const_le_L (k := k) c₂⁻¹] with C h1 h2
    have hμ := C.μ_pos
    have h3 : C.μ⁻¹ = C.Λ ^ (16 : ℤ) := by
      rw [C.μ_eq, inv_inv]; exact (zpow_natCast C.Λ 16).symm
    have hz := Λz_pos C 16
    rw [norm_inv, pow_one, ← h3]
    calc ‖sig C.μ‖⁻¹ ≤ (c₂ * C.μ)⁻¹ := inv_anti₀ (by positivity) h1.1
      _ = c₂⁻¹ * C.μ⁻¹ := by rw [mul_inv]
      _ ≤ C.L * C.μ⁻¹ := by gcongr
  have h2 := ((hs.cl.lift3_mul (UB_mik.mul (UB_gam.mul UB_DiC)) hs.van3).prim3
    (by filter_upwards [hs.van3] with C h using h.mul_left _) (-3)).at3
  exact h1.coef_mul h2 (by linarith)

theorem van3_vpi (C : Config k) (G : Prof) : Van3 C (G * lift 3 (vpi C.μ)) := fun t x y θ _ hθ => by
  change G _ * vpi C.μ θ = 0
  rw [vpi_zero (Or.inr hθ.le), mul_zero]

theorem isO_vpi_mul {G : Fam k 4 ℂ} {d : ℤ} (hG : IsO F2 G (Wt d one1)) :
    IsO F2 (fun C => G C * lift 3 (vpi C.μ)) (Wt d one1) := by
  have h1 : IsO F2 (fun C : Config k => (lift 3 (vpi C.μ) : Prof)) (Wt 0 one1) := by
    refine ((isO_V_mul UB_gam UB_VpC).neg).congr' fun C => ?_
    rw [vpi, map_neg]
  exact (h1.coef_mul hG (d := d) (by linarith)).congr' fun C => mul_comm _ _

theorem van3_fres (hs : LineSrc b s) : ∀ᶠ C in ev k, Van3 C (fres C (s C)) := by
  filter_upwards [hs.van3] with C h t x y θ ht hθ
  have e : (![t, x, y, θ] : Pt 4) 3 = θ := rfl
  rw [fres_apply, h t x y θ ht hθ, e, vpi_zero (Or.inr hθ.le)]; ring

theorem isO_fres (hs : LineSrc b s) : IsO F2 (fun C => fres C (s C)) (Wt (b + 16) one1) := by
  have h1 := (hs.cl.up (by linarith : b ≤ b + 16)).sub (isO_vpi_mul (isO_adot hs))
  have h2 : ∀ᶠ C in ev k, Van3 C (s C - adot C (s C) * lift 3 (vpi C.μ)) := by
    filter_upwards [hs.van3] with C h t x y θ ht hθ
    rw [coe_sub, Pi.sub_apply, h t x y θ ht hθ, van3_vpi C _ t x y θ ht hθ, sub_zero]
  exact isO_mik.coef_mul (h1.lift3_mul UB_DiC h2) (by linarith)

theorem isO_Pres (hs : LineSrc b s) : IsO F2 (fun C => Pres C (s C)) (Wt (b + 16) one1) :=
  ((isO_fres hs).lift3_mul UB_gam (van3_fres hs)).prim3
    (by filter_upwards [van3_fres hs] with C h using h.mul_left _) (-3)

theorem isO_Qres (hs : LineSrc b s) : IsO F2 (fun C => Qres C (s C)) (Wt (b + 16) one1) :=
  ((isO_fres hs).lift3_mul UB_chs (van3_fres hs)).prim3
    (by filter_upwards [van3_fres hs] with C h using h.mul_left _) 3

theorem isO_Γc {𝓕 : Frame k 4} : IsO 𝓕 (fun C : Config k => (const ((C.Γ : ℝ) : ℂ) : Prof)) (Wt 200 one1) := by
  refine isO_const_wt ⟨0, Eventually.of_forall fun C => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos C.Γ_pos, pow_zero, one_mul, C.Γ_eq]
  exact le_of_eq (zpow_natCast C.Λ 200).symm

theorem isO_Γinv {𝓕 : Frame k 4} :
    IsO 𝓕 (fun C : Config k => (const ((C.Γ⁻¹ : ℝ) : ℂ) : Prof)) (Wt (-200) one1) := by
  refine isO_const_wt ⟨0, Eventually.of_forall fun C => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 C.Γ_pos), pow_zero, one_mul, C.Γ_eq]
  exact le_of_eq ((C.inv_pow_eq 200).trans
    (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num : (-((200 : ℕ) : ℤ)) = -200)))

theorem isO_alres (hs : LineSrc b s) : IsO F2 (fun C => alres C (s C)) (Wt (b + 66) one1) :=
  isO_Γc.coef_mul ((isO_adot hs).prim2 (d := b - 134) (by linarith)) (by linarith)

theorem isO_ztres (hs : LineSrc b s) : IsO F2 (fun C => ztres C (s C)) (Wt (b + 16) one1) := by
  have v1 := ((isO_V_mul UB_chs UB_VpC).coef_mul (isO_Pres hs) (d := b + 16) (by linarith)).sub
    ((isO_V_mul UB_gam UB_VpC).coef_mul (isO_Qres hs) (d := b + 16) (by linarith))
  refine ((isO_fres hs).sub v1).congr' fun C => ?_
  rw [ztres, upres, map_mul, map_mul]; ring

/-- **The solvability condition.** -/
theorem Pres_zero (hs : LineSrc b s) : ∀ᶠ C in ev k, ∀ t x y θ : ℝ, t ∈ J2 C → 3 < |θ| →
    Pres C (s C) ![t, x, y, θ] = 0 := by
  obtain ⟨c₂, hc₂, hm⟩ := ev_mode (k := k)
  filter_upwards [van3_fres hs, hm] with C h1 h2 t x y θ ht hθ
  have hμ := C.μ_pos
  have hsig : sig C.μ ≠ 0 := fun h => by
    have h3 := h2.1
    rw [h, norm_zero] at h3
    have := mul_pos hc₂ hμ
    linarith
  set G : Prof := lift 3 (gam C.μ) * fres C (s C) with hG
  have hGz : ∀ u, 3 < |u| → G ![t, x, y, u] = 0 := fun u hu => by
    change _ * fres C (s C) _ = 0
    rw [h1 t x y u ht hu, mul_zero]
  have hint : ∀ a b, IntervalIntegrable (fun u => G ![t, x, y, u]) volume a b := fun a b =>
    (cont3 G t x y).intervalIntegrable _ _
  -- the integral over `(-3, 3)`
  have key : ∫ u in (-3 : ℝ)..3, G ![t, x, y, u] = 0 := by
    set I := ∫ u in (-3 : ℝ)..3, (lift 3 (const (mik C) * (gam C.μ * Di C.μ)) * s C : Prof) ![t, x, y, u] with hI
    have ha : ∀ u, adot C (s C) ![t, x, y, u] = (sig C.μ)⁻¹ * I := fun u => by
      change (sig C.μ)⁻¹ * at3 _ _ = _
      rw [at3_vec, prim3_vec]
    have e1 : ∀ u, G ![t, x, y, u] = (lift 3 (const (mik C) * (gam C.μ * Di C.μ)) * s C : Prof) ![t, x, y, u] -
        (sig C.μ)⁻¹ * I * (gam C.μ u * vpi C.μ u * (-Complex.I / ((kap0 C.μ : ℝ) : ℂ) * Di C.μ u)) := fun u => by
      change gam C.μ u * (mik C * (Di C.μ u * (s C _ - adot C (s C) _ * vpi C.μ u))) =
        mik C * (gam C.μ u * Di C.μ u) * s C _ - _
      rw [ha, mik]
      push_cast; ring
    have c2 : Continuous fun u : ℝ => (sig C.μ)⁻¹ * I * (gam C.μ u * vpi C.μ u *
        (-Complex.I / ((kap0 C.μ : ℝ) : ℂ) * Di C.μ u)) :=
      continuous_const.mul (((gam C.μ).continuous.mul (vpi C.μ).continuous).mul
        (continuous_const.mul (Di C.μ).continuous))
    simp only [e1]
    rw [intervalIntegral.integral_sub ((cont3 _ t x y).intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change I - (sig C.μ)⁻¹ * I * sig C.μ = 0
    field_simp
    ring
  rw [Pres, prim3_vec]
  rcases lt_abs.1 hθ with h | h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-3) 3) (hint 3 θ), key, zero_add]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le h.le] at hu
    exact hGz u (hu.1.trans_le (le_abs_self u))
  · have e : ∀ u ∈ uIoc (-3 : ℝ) θ, u ≠ -3 → G ![t, x, y, u] = 0 := fun u hu hne => by
      rw [uIoc_of_ge (by linarith)] at hu
      have : u < -3 := lt_of_le_of_ne hu.2 hne
      exact hGz u (by rw [abs_of_neg (by linarith)]; linarith)
    have hae : ∀ᵐ u : ℝ, u ∈ ({-3} : Set ℝ)ᶜ := compl_mem_ae_iff.2 (measure_singleton (-3 : ℝ))
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [hae] with u h3 h4 using e u h4 fun h5 => h3 h5

/-- The cut-off error is negligible. -/
theorem negl_eps0_ures (hs : LineSrc b s) : Negl (fun C => eps0 C.L (ures C (s C))) := by
  have h1 : IsO F2 (fun C => alres C (s C) - Qres C (s C)) (Wt (b + 66) one1) :=
    (isO_alres hs).sub ((isO_Qres hs).up (by linarith))
  refine (negl_gcut_gam.mul_right h1).congr ?_
  filter_upwards [Pres_zero hs, ev_const_le_L (k := k) 8] with C h2 hL p hp
  filter_upwards [(isOpen_J2 C).mem_nhds hp.1] with q hq
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  rw [eps0_ures]
  change _ = _ + gcut (chcC C.L) (chs C.μ) θ * Pres C (s C) _
  have e : gcut (chcC C.L) (chs C.μ) θ * Pres C (s C) ![t, x, y, θ] = 0 := by
    by_cases hθ : |θ| < C.L - 1
    · rw [gcut_chcC_zero hθ, zero_mul]
    · rw [h2 t x y θ hq (by linarith [not_lt.1 hθ]), mul_zero]
  rw [e, add_zero]

theorem al_one (C : Config k) : C.al ((1 : ℕ) : ℤ) = kap0 C.μ := by rw [al_nat]; simp [Config.k0]

/-- **Lemma 8.4, the resonant component.** -/
theorem solver_resonant (hs : LineSrc b s) : ∃ ζ υ s₁ : Fam k 4 ℂ, LineOut 1 1 b (b + 66) s ζ υ s₁ := by
  obtain ⟨c₂, hc₂, hm⟩ := ev_mode (k := k)
  have hFK : ∀ C, VanK C (s C) → VanK C (fres C (s C)) := fun C h t x y θ hK hθ => by
    have e : (![t, x, y, θ] : Pt 4) 3 = θ := rfl
    rw [fres_apply, h t x y θ hK hθ, e, vpi_zero (hθ.imp le_of_lt le_of_lt)]; ring
  have hVK : ∀ (C : Config k) (G : Prof), VanK C (lift 3 (Vp C.μ) * G : Prof) := fun C G t x y θ _ h => by
    change Vp C.μ θ * G _ = 0
    rw [Vp_zero (h.imp le_of_lt le_of_lt)]; ring
  have hVT : ∀ (C : Config k) (G : Prof), SupT 5 (lift 3 (Vp C.μ) * G : Prof) := fun C G t x y θ h => by
    change Vp C.μ θ * G _ = 0
    rw [Vp_zero (Or.inr (by linarith))]; ring
  have hϖT : ∀ (C : Config k) (G : Prof), SupT 5 (G * lift 3 (vpi C.μ) : Prof) := fun C G t x y θ h => by
    change G _ * vpi C.μ θ = 0
    rw [vpi_zero (Or.inr (by linarith)), mul_zero]
  have hϖK : ∀ (C : Config k) (G : Prof), VanK C (G * lift 3 (vpi C.μ) : Prof) := fun C G t x y θ _ h => by
    change G _ * vpi C.μ θ = 0
    rw [vpi_zero (h.imp le_of_lt le_of_lt), mul_zero]
  have hadZ : ∀ C, SupZ (1 / 4) (adot C (s C)) := fun C =>
    ((((hs.supZ C).mul_left _).prim3 _).at3).mul_left _
  have hfT : ∀ C, SupT 5 (fres C (s C)) := fun C => (((hs.supT C).sub (hϖT C _)).mul_left _).mul_left _
  have hfZ : ∀ C, SupZ (1 / 4) (fres C (s C)) := fun C =>
    (((hs.supZ C).sub ((hadZ C).mul_right _)).mul_left _).mul_left _
  have hUZ : ∀ C, SupZ (1 / 4) (upres C (s C)) := fun C =>
    ((((hfZ C).mul_left _).prim3 _).mul_left _).sub ((((hfZ C).mul_left _).prim3 _).mul_left _)
  have hzT : ∀ C, SupT 5 (ztres C (s C)) := fun C => (hfT C).sub (hVT C _)
  have hzZ : ∀ C, SupZ (1 / 4) (ztres C (s C)) := fun C => (hfZ C).sub ((hUZ C).mul_left _)
  have hzK : ∀ᶠ C in ev k, VanK C (ztres C (s C)) := by
    filter_upwards [hs.van] with C h
    have h1 := (hFK C h).add (hVK C (-upres C (s C)))
    have e : ztres C (s C) = fres C (s C) + lift 3 (Vp C.μ) * -upres C (s C) := by rw [ztres]; ring
    rw [e]; exact h1
  have halZ : ∀ C, SupZ (1 / 4) (alres C (s C)) := fun C => ((hadZ C).prim0 _).mul_left _
  have hζT : ∀ C, SupT 5 (zres C (s C)) := fun C => (hϖT C _).add (hzT C)
  refine ⟨fun C => zres C (s C), fun C => ures C (s C), fun C => const ((C.Γ⁻¹ : ℝ) : ℂ) * pd 0 (ztres C (s C)),
    hζT, fun C => ((halZ C).mul_right _).add (hzZ C), ?_, ?_, ?_, ?_,
    fun C => ((hzT C).pd 0).mul_left _, fun C => ((hzZ C).pd 0).mul_left _, ?_, ?_⟩
  · filter_upwards [hzK] with C h using (hϖK C _).add h
  · exact (isO_vpi_mul (isO_alres hs)).add ((isO_ztres hs).up (by linarith))
  · refine negl_inv (al_ge (by norm_num)) hζT ?_ (negl_eps0_ures hs)
    filter_upwards [hm] with C h
    rw [al_one]
    exact ures_ode (fun h0 => by rw [h0, norm_zero] at h; linarith [h.2.1]) _
  · filter_upwards [hs.van, ev_const_le_L (k := k) 8] with C h1 hL t x y θ ht
    have hκ := kap0_pos C.μ
    have hκC : ((kap0 C.μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    have hΓC : ((C.Γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast C.Γ_pos.ne'
    have hik : C.ik ((1 : ℕ) : ℤ) = Complex.I * ((kap0 C.μ : ℝ) : ℂ) := by
      rw [Config.ik]; simp [Config.k0]
    have hjh : ((((1 : ℕ) : ℝ) * C.hr : ℝ) : ℂ) = ((kap0 C.μ : ℝ) : ℂ) * ((C.μ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [Config.hr, Config.k0]; push_cast; ring
    have hv0 : ((d1 W0 θ : ℝ) : ℂ) = -((vW θ : ℝ) : ℂ) := by rw [vW_apply]; push_cast; ring
    -- the derivative in time
    have ht0 : pd 0 (zres C (s C)) ![t, x, y, θ] = ((C.Γ : ℝ) : ℂ) * adot C (s C) ![t, x, y, θ] * vpi C.μ θ +
        pd 0 (ztres C (s C)) ![t, x, y, θ] := by
      rw [zres, map_add, pd_mul, pd0_alres, pd_lift_ne (i := (0 : Fin 4)) (j := 3) (by decide), mul_zero, zero_add, mul_comm]; rfl
    have hz : zres C (s C) ![t, x, y, θ] = mik C * (Di C.μ θ * (s C ![t, x, y, θ] -
        adot C (s C) ![t, x, y, θ] * vpi C.μ θ)) - Vp C.μ θ * ures C (s C) ![t, x, y, θ] := by
      rw [zres_eq]; rfl
    change _ * pd 0 (zres C (s C)) _ + _ * zres C (s C) _ - _ * ures C (s C) _ =
      _ + ((C.Γ⁻¹ : ℝ) : ℂ) * pd 0 (ztres C (s C)) _
    rw [ht0, hz, hik, hjh, hv0, mik]
    by_cases hθ : 2 ≤ |θ|
    · have e1 := den_mul_Di (μ := C.μ) hθ
      have e2 : Vp C.μ θ = ((vW θ : ℝ) : ℂ) * Di C.μ θ := congrArg (fun F : SF ℝ ℂ => F θ) (Vp_eq_Di _)
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [e2]
      push_cast
      set A := ((kap0 C.μ : ℝ) : ℂ)
      have haa : A * A⁻¹ = 1 := mul_inv_cancel₀ hκC
      set G := ((C.Γ : ℝ) : ℂ)
      have hgg : G⁻¹ * G = 1 := inv_mul_cancel₀ hΓC
      set m := ((C.μ : ℝ) : ℂ)
      set U := ((U0 θ : ℝ) : ℂ)
      set D := Di C.μ θ
      set S := s C ![t, x, y, θ]
      set Y := ures C (s C) ![t, x, y, θ]
      set v := ((vW θ : ℝ) : ℂ)
      set a := adot C (s C) ![t, x, y, θ]
      set w := vpi C.μ θ
      set z := pd 0 (ztres C (s C)) ![t, x, y, θ]
      have e3 : (A * m + Complex.I * A * U) = Complex.I * A * (U - Complex.I * m) := by
        linear_combination (A * m) * hI
      rw [e3]
      linear_combination (-(Complex.I * Complex.I) * (A * A⁻¹) * (S - a * w) - Complex.I * A * v * Y) * e1 -
        (A * A⁻¹ * (S - a * w)) * hI + (S - a * w) * haa + a * w * hgg
    · have h2 : |θ| < 2 := not_le.1 hθ
      have hs0 : s C ![t, x, y, θ] = 0 := vanK_all hL (hs.supT C) (hs.supZ C) h1 ht (Or.inl h2)
      rw [hs0, Vp_zero (Or.inl h2.le), vW_zero (Or.inl h2.le), vpi_zero (Or.inl h2.le)]
      push_cast; ring
  · filter_upwards [hzK] with C h using (h.pd 0).mul_left _
  · have h1 : IsO F2 (fun C => pd 0 (ztres C (s C))) (Wt (b + 166) one1) :=
      (isO_ztres hs).pd0 (by push_cast; linarith)
    exact isO_Γinv.coef_mul h1 (by linarith)

end Classes

end MHD
