/-
Lemmas 7.4 and 8.4 of the paper: the solution of the linearised equation for one component with
wavenumber different from zero.  First, the common tools and the case `|ℓ| ≥ 2` or `j ≥ 2`.
-/
import Mhd.Stage2.LineOps

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The cut-off `χ_c` as a complex function. -/
def chcC (L : ℝ) : SF ℝ ℂ := SF.ofReal (chic L)

/-- The error `2χ_c'∂_θυ + χ_c''υ`. -/
def eps0 (L : ℝ) (υ : Prof) : Prof :=
  const 2 * lift 3 (d1 (chcC L)) * pd 3 υ + lift 3 (d1 (d1 (chcC L))) * υ

theorem supT_chcC (L : ℝ) : SupT L (lift 3 (chcC L) : Prof) := supT_chic L

theorem supT_of_lift {L : ℝ} {f : SF ℝ ℂ} (h : ∀ θ, L < |θ| → f θ = 0) : SupT L (lift 3 f : Prof) :=
  fun _ _ _ θ hθ => h θ hθ

theorem supT_d1 {L : ℝ} {f : SF ℝ ℂ} (h : SupT L (lift 3 f : Prof)) : SupT L (lift 3 (d1 f) : Prof) := by
  have := h.pd 3; rwa [pd_lift_self] at this

theorem supT_eps0 (L : ℝ) (υ : Prof) : SupT L (eps0 L υ) :=
  (((supT_d1 (supT_chcC L)).mul_left _).mul_right _).add ((supT_d1 (supT_d1 (supT_chcC L))).mul_right _)

theorem perOK_L (C : Config k) {F : Prof} (h : SupT C.L F) : PerOK C.P F := Config.PerOK_of h

/-- **The periodic inverse and the inverse on the line.** If `∂_θ²υ = a²υ + ζ` on the line, with `ζ`
supported in `|θ| ≤ 5`, the periodic inverse of `per ζ` is `per(χ_c υ)` up to the cut-off error. -/
theorem Dp_per {C : Config k} {a : ℝ} (ha : 0 < a) (hL : 6 ≤ C.L) {υ ζ : Prof} (hζ : SupT 5 ζ)
    (h : pd 3 (pd 3 υ) = const ((a ^ 2 : ℝ) : ℂ) * υ + ζ) :
    C.Dp a (per C.P ζ) = per C.P (lift 3 (chcC C.L) * υ) - C.Dp a (per C.P (eps0 C.L υ)) := by
  set χ : Prof := lift 3 (chcC C.L) with hχ
  have o1 : PerOK C.P (χ * υ) := perOK_L C ((supT_chcC C.L).mul_right _)
  have o2 : PerOK C.P (eps0 C.L υ) := perOK_L C (supT_eps0 _ _)
  have o3 : PerOK C.P ζ := perOK5 C hζ
  have hχζ : χ * ζ = ζ := by
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    change ((chic C.L θ : ℝ) : ℂ) * ζ _ = ζ _
    by_cases hθ : |θ| ≤ 5
    · rw [chic_one (by linarith)]; simp
    · rw [hζ t x y θ (not_le.1 hθ), mul_zero]
  have hd : pd 3 (pd 3 (χ * υ)) = const ((a ^ 2 : ℝ) : ℂ) * (χ * υ) + (ζ + eps0 C.L υ) := by
    have e1 : pd 3 χ = lift 3 (d1 (chcC C.L)) := pd_lift_self _ _
    have e2 : pd 3 (lift 3 (d1 (chcC C.L)) : Prof) = lift 3 (d1 (d1 (chcC C.L))) := pd_lift_self _ _
    have two : (const 2 : Prof) = 2 := map_ofNat const 2
    rw [pd_mul, map_add, pd_mul, pd_mul, e1, e2, h, eps0, two]
    linear_combination hχζ
  have h1 := Config.Dp_pd3_pd3 ha (perT_per o1)
  have oc : PerOK C.P (const ((a ^ 2 : ℝ) : ℂ) * (χ * υ)) := o1.mul_left _
  have hconst : per C.P (const ((a ^ 2 : ℝ) : ℂ) * (χ * υ)) = const ((a ^ 2 : ℝ) : ℂ) * per C.P (χ * υ) :=
    (per_mul_per (Slow.const _).perT o1).symm
  rw [pd_per o1, pd_per (o1.pd 3), hd, per_add oc (o3.add o2), per_add o3 o2, hconst, Config.Dp_add,
    Config.Dp_add, Config.Dp_const_mul] at h1
  linear_combination h1

/-- The conclusions of Lemma 8.4 for one component: `ζ` is the solution on the line, `υ` its stream
function, `s₁` the error. -/
structure LineOut (j ℓ : ℕ) (b e : ℤ) (s ζ υ s₁ : Fam k 4 ℂ) : Prop where
  supT : ∀ C, SupT 5 (ζ C)
  supZ : ∀ C, SupZ (1 / 4) (ζ C)
  van : ∀ᶠ C in ev k, VanK C (ζ C)
  cl : IsO F2 ζ (Wt e one1)
  inv : Negl (fun C => C.Dp (C.al ℓ) (per C.P (ζ C)) - per C.P (lift 3 (chcC C.L) * υ C))
  eq : ∀ᶠ C in ev k, ∀ t x y θ : ℝ, t ∈ J2 C →
    ((C.Γ⁻¹ : ℝ) : ℂ) * pd 0 (ζ C) ![t, x, y, θ] + ((((j : ℝ) * C.hr : ℝ) : ℂ) + C.ik ℓ * ((U0 θ : ℝ) : ℂ)) *
      ζ C ![t, x, y, θ] - C.ik ℓ * ((d1 W0 θ : ℝ) : ℂ) * υ C ![t, x, y, θ] =
      s C ![t, x, y, θ] + s₁ C ![t, x, y, θ]
  supT₁ : ∀ C, SupT 5 (s₁ C)
  supZ₁ : ∀ C, SupZ (1 / 4) (s₁ C)
  van₁ : ∀ᶠ C in ev k, VanK C (s₁ C)
  cl₁ : IsO F2 s₁ (Wt (b - 18) one1)

/-- The hypotheses on the source. -/
structure LineSrc (b : ℤ) (s : Fam k 4 ℂ) : Prop where
  supT : ∀ C, SupT 5 (s C)
  supZ : ∀ C, SupZ (1 / 4) (s C)
  van : ∀ᶠ C in ev k, VanK C (s C)
  cl : IsO F2 s (Wt b one1)

/-- The source vanishes outside of the rings, at the times of the second stage. -/
theorem vanK_all {C : Config k} (hL : 8 ≤ C.L) {F : Prof} (hT : SupT 5 F) (hZ : SupZ (1 / 4) F)
    (hv : VanK C F) {t x y θ : ℝ} (ht : t ∈ J2 C) (hθ : |θ| < 2 ∨ 3 < |θ|) : F ![t, x, y, θ] = 0 := by
  by_cases h5 : 5 < |θ|
  · exact hT t x y θ h5
  · by_cases hxy : 1 / 4 < |x| ∨ 1 / 4 < |y|
    · exact hZ t x y θ hxy
    · rw [not_or, not_lt, not_lt] at hxy
      rw [not_lt] at h5
      exact hv t x y θ ⟨ht, by linarith [hxy.1], by linarith [hxy.2], by linarith⟩ hθ

theorem LineSrc.van3 {b : ℤ} {s : Fam k 4 ℂ} (h : LineSrc b s) : ∀ᶠ C in ev k, Van3 C (s C) := by
  filter_upwards [h.van, ev_const_le_L (k := k) 8] with C h1 hL t x y θ ht hθ
  exact vanK_all hL (h.supT C) (h.supZ C) h1 ht (Or.inr hθ)

/-- The potential, multiplied by functions of `θ`, is `O(1)`. -/
theorem isO_V_mul {f : Config k → SF ℝ ℂ} {μ' : Config k → ℝ} (hf : UB f)
    (hV : UB fun C => Vp (μ' C)) : IsO F2 (fun C => (lift 3 (Vp (μ' C) * f C) : Prof)) (Wt 0 one1) := by
  refine (isO_lift3_cut (hV.mul hf)).congr' fun C => ?_
  congr 1
  ext θ
  change Vp (μ' C) θ * f C θ * ((cut 3 4 θ : ℝ) : ℂ) = Vp (μ' C) θ * f C θ
  by_cases hθ : |θ| ≤ 3
  · rw [cut_eq_one (by norm_num) (by norm_num) hθ]; simp
  · rw [Vp_zero (Or.inr (not_le.1 hθ).le)]; ring

/-! ### Uniform bounds for the special functions -/

theorem ev_μ_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C in ev k, C.μ ≤ ε := by
  filter_upwards [ev_const_le_L (k := k) ε⁻¹] with C hC
  have h1 : C.L ≤ C.Λ := by
    have := C.L_pow_le_Λ (n := 1) (by have := C.hQ₁; omega)
    rwa [pow_one] at this
  have h2 : C.Λ ≤ C.Λ ^ 16 := le_self_pow₀ C.one_le_Λ (by norm_num)
  rw [C.μ_eq, inv_le_comm₀ (pow_pos C.Λ_pos _) hε]
  exact hC.trans (h1.trans h2)

section Uniform

variable {j ℓ : ℕ}

/-- The parameter `jμ/ℓ`. -/
def mup (C : Config k) (j ℓ : ℕ) : ℝ := j * C.μ / ℓ

theorem ev_mup_le (j ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C in ev k, |mup C j ℓ| ≤ ε := by
  have h : 0 < ε / (j + 1) := by positivity
  filter_upwards [ev_μ_le (k := k) h] with C hC
  have hμ := C.μ_pos
  rw [mup, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · rw [hℓ]; simp; exact hε.le
  · have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    calc j * C.μ / ℓ ≤ j * C.μ := div_le_self (by positivity) hℓ1
      _ ≤ (j + 1) * (ε / (j + 1)) := by gcongr; linarith
      _ = ε := by field_simp

theorem al_nat (C : Config k) (ℓ : ℕ) : C.al (ℓ : ℤ) = ℓ * C.k0 := by
  rw [Config.al]; simp

theorem al_le (C : Config k) (ℓ : ℕ) : C.al (ℓ : ℤ) ≤ ℓ * kmax := by
  rw [al_nat]; have := (k0_mem C).2; gcongr

theorem UB_Jo (j ℓ : ℕ) : UB (fun C : Config k => Jo (C.al (ℓ : ℤ)) (mup C j ℓ)) := by
  intro n
  have hkm : 0 ≤ kmax := kmin_pos.le.trans kmin_le_kmax
  obtain ⟨B, h0, hB⟩ := exists_bound_Jo (ℓ * kmax) (by positivity) n
  refine ⟨B, h0, ?_⟩
  filter_upwards [ev_mup_le (k := k) j ℓ one_pos] with C h1 θ hθ
  refine hB _ _ _ ?_ h1 hθ
  rw [abs_of_nonneg (by rw [al_nat]; have := C.k0_pos; positivity)]; exact al_le C ℓ

theorem UB_Vp (j ℓ : ℕ) : UB (fun C : Config k => Vp (mup C j ℓ)) := by
  intro n
  obtain ⟨B, h0, hB⟩ := exists_bound_Vp n
  refine ⟨B, h0, ?_⟩
  filter_upwards [ev_mup_le (k := k) j ℓ one_pos] with C h1 θ _
  exact hB _ θ h1

theorem UB_Di (j ℓ : ℕ) : UB (fun C : Config k => Di (mup C j ℓ)) := by
  intro n
  obtain ⟨B, h0, hB⟩ := exists_bound_Di n
  refine ⟨B, h0, ?_⟩
  filter_upwards [ev_mup_le (k := k) j ℓ one_pos] with C h1 θ hθ
  exact hB _ θ h1 hθ

end Uniform

/-! ### The solution formula -/

section Formula

variable (a μ' : ℝ) (F : Prof)

/-- The two primitives of the solution formula. -/
def Gp : Prof := prim 3 (-3) (lift 3 (cr (Jo a μ')) * F)
def Gm : Prof := prim 3 3 (lift 3 (Jo a μ') * F)

/-- The solution of `υ'' - (a² - V)υ = F` which decays. -/
def Up : Prof := const (((2 * Fw a μ')⁻¹ : ℝ) : ℂ) *
  (lift 3 (Jo a μ') * Gp a μ' F - lift 3 (cr (Jo a μ')) * Gm a μ' F)

theorem cr_ode {κ μ : ℝ} {y : SF ℝ ℂ} (h : d1 (d1 y) = qJ κ μ * y) : d1 (d1 (cr y)) = qJ κ μ * cr y :=
  conj_rfR_ode h

theorem d1_cr (f : SF ℝ ℂ) : d1 (cr f) = -cr (d1 f) := by rw [cr, d1_conj, d1_rfR, map_neg]; rfl

/-- The Wronskian of the two Jost solutions is `2F(a, μ')`. -/
theorem wronskian_Jo (θ : ℝ) : d1 (Jo a μ') θ * cr (Jo a μ') θ - Jo a μ' θ * d1 (cr (Jo a μ')) θ =
    ((2 * Fw a μ' : ℝ) : ℂ) := by
  rw [wronskian_const (Jo_ode a μ') (cr_ode (Jo_ode a μ')) θ 0, d1_cr]
  change d1 (Jo a μ') 0 * (starRingEnd ℂ) (Jo a μ' (-0)) - Jo a μ' 0 * -(starRingEnd ℂ) (d1 (Jo a μ') (-0)) = _
  rw [neg_zero, Fw]
  have h := Complex.add_conj ((starRingEnd ℂ) (Jo a μ' 0) * d1 (Jo a μ') 0)
  rw [map_mul, Complex.conj_conj] at h
  rw [← h]; ring

variable {a μ' F}

theorem pd3_Up : pd 3 (Up a μ' F) = const (((2 * Fw a μ')⁻¹ : ℝ) : ℂ) *
    (lift 3 (d1 (Jo a μ')) * Gp a μ' F - lift 3 (d1 (cr (Jo a μ'))) * Gm a μ' F) := by
  rw [Up, pd_mul, pd_const, map_sub, pd_mul, pd_mul, Gp, Gm, pd_prim_self, pd_prim_self, pd_lift_self,
    pd_lift_self]
  ring

/-- **The equation for `υ`.** -/
theorem Up_ode (hW : Fw a μ' ≠ 0) : pd 3 (pd 3 (Up a μ' F)) = lift 3 (qJ a μ') * Up a μ' F + F := by
  have hw : (const (((2 * Fw a μ')⁻¹ : ℝ) : ℂ) : Prof) *
      (lift 3 (d1 (Jo a μ')) * lift 3 (cr (Jo a μ')) - lift 3 (Jo a μ') * lift 3 (d1 (cr (Jo a μ')))) = 1 := by
    ext p
    change (((2 * Fw a μ')⁻¹ : ℝ) : ℂ) * (d1 (Jo a μ') (p 3) * cr (Jo a μ') (p 3) -
      Jo a μ' (p 3) * d1 (cr (Jo a μ')) (p 3)) = 1
    rw [wronskian_Jo, ← Complex.ofReal_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hW), Complex.ofReal_one]
  rw [pd3_Up, pd_mul, pd_const, map_sub, pd_mul, pd_mul, pd_lift_self, pd_lift_self, Jo_ode,
    cr_ode (Jo_ode a μ'), map_mul, map_mul, Up, Gp, Gm, pd_prim_self, pd_prim_self]
  linear_combination F * hw

/-- The vorticity `ζ = F - Vυ`. -/
def Zt (a μ' : ℝ) (F : Prof) : Prof := F - lift 3 (Vp μ') * Up a μ' F

theorem Up_ode' (hW : Fw a μ' ≠ 0) :
    pd 3 (pd 3 (Up a μ' F)) = const ((a ^ 2 : ℝ) : ℂ) * Up a μ' F + Zt a μ' F := by
  have e : (lift 3 (qJ a μ') : Prof) = const ((a ^ 2 : ℝ) : ℂ) - lift 3 (Vp μ') := by rw [qJ, map_sub]; rfl
  rw [Up_ode hW, Zt, e]; ring

/-- The cut-off error of `υ`. -/
theorem eps0_Up (L : ℝ) : eps0 L (Up a μ' F) = const (((2 * Fw a μ')⁻¹ : ℝ) : ℂ) *
    (lift 3 (gcut (chcC L) (Jo a μ')) * Gp a μ' F - lift 3 (gcut (chcC L) (cr (Jo a μ'))) * Gm a μ' F) := by
  have h : ∀ y : SF ℝ ℂ, (lift 3 (gcut (chcC L) y) : Prof) =
      const 2 * lift 3 (d1 (chcC L)) * lift 3 (d1 y) + lift 3 (d1 (d1 (chcC L))) * lift 3 y := fun y => by
    rw [gcut, map_add, map_mul, map_mul, map_mul]; rfl
  rw [eps0, pd3_Up, h, h, Up]; ring

end Formula

end MHD
