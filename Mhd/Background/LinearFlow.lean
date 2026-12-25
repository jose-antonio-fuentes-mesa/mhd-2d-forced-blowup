/-
Lemma 4.1 of the paper: the linear flow near the origin of a pump, and the times of the pulses.
-/
import Mhd.Background.MatrixODE
import Mhd.Background.Phase

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem contDiff_org : ContDiff ℝ ∞ org := contDiff_pi.2 fun i => by
  fin_cases i <;> [exact contDiff_id; exact contDiff_const; exact contDiff_const]

/-- The function `d(t)` as an element of `SF ℝ ℝ`. -/
def strainDS (φ : SF3 ℝ) (Ω : ℝ) : SF ℝ ℝ := const Ω⁻¹ * comp org contDiff_org (pd 2 (pd 2 φ))

theorem strainDS_coe (φ : SF3 ℝ) (Ω : ℝ) : ⇑(strainDS φ Ω) = strainD φ Ω := rfl

theorem Dmat_eq (φ : SF3 ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (t : ℝ) :
    Dmat φ 0 0 t = Ω * strainE₁ φ Ω t ∧ Dmat φ 0 1 t = -(Ω * strainD φ Ω t) ∧
      Dmat φ 1 0 t = Ω * (1 + strainE₂ φ Ω t) ∧ Dmat φ 1 1 t = -(Ω * strainE₁ φ Ω t) := by
  have e00 : Dmat φ 0 0 t = -(pd 1 (pd 2 φ) (org t)) := rfl
  have e01 : Dmat φ 0 1 t = -(pd 2 (pd 2 φ) (org t)) := rfl
  have e10 : Dmat φ 1 0 t = pd 1 (pd 1 φ) (org t) := rfl
  have e11 : Dmat φ 1 1 t = pd 1 (pd 2 φ) (org t) := rfl
  rw [e00, e01, e10, e11, strainE₁, strainE₂, strainD]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  ring

theorem Dmat_trace (φ : SF3 ℝ) (t : ℝ) : Dmat φ 0 0 t + Dmat φ 1 1 t = 0 := by
  have e00 : Dmat φ 0 0 t = -(pd 1 (pd 2 φ) (org t)) := rfl
  have e11 : Dmat φ 1 1 t = pd 1 (pd 2 φ) (org t) := rfl
  rw [e00, e11]; ring

/-- Bounds for the increments of a function from bounds for the derivative. -/
theorem sub_le_of_deriv_le {f g f' g' : ℝ → ℝ} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (h : ∀ t ∈ Icc a b, f' t ≤ g' t) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) : f y - f x ≤ g y - g x := by
  have hm : MonotoneOn (fun t => g t - f t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => ((hg t ht).sub (hf t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hg t (interior_subset ht)).sub
        (hf t (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have hd := ((hg t (interior_subset ht)).sub (hf t (interior_subset ht))).deriv
    rw [show deriv (fun t => g t - f t) t = g' t - f' t from hd]
    linarith [h t (interior_subset ht)]
  have := hm hx hy hxy
  simp only at this
  linarith

/-- A function with zero derivative on an interval is constant there. -/
theorem eq_of_d1_eq_zero (f : SF ℝ ℝ) {a b : ℝ} (h : ∀ t ∈ Icc a b, d1 f t = 0) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : f x = f y := by
  have key : ∀ z ∈ Icc a b, f z = f a := by
    refine constant_of_has_deriv_right_zero f.continuous.continuousOn fun z hz => ?_
    have := f.hasDerivAt z
    rw [h z ⟨hz.1, hz.2.le⟩] at this
    exact this.hasDerivWithinAt
  rw [key x hx, key y hy]

section Main

variable {L c : ℝ} {N : ℕ} {t₀ t₁ Ω : ℝ} {φ : SF3 ℝ}

/-- The bounds for the coefficients, in terms of `ρ = Ω √d`. -/
theorem coeff_bounds (hL : 2 ≤ L) (hc0 : 0 < c) {M : ℝ} (h : Rotates φ t₀ t₁ L c M Ω) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) :
    0 < strainD φ Ω t ∧ strainD φ Ω t ≤ 1 ∧ L ^ c * strainD φ Ω t ≤ 1 ∧
      1 ≤ Ω * √(strainD φ Ω t) ∧ Ω * √(strainD φ Ω t) ≤ L ∧
      |Ω * strainE₁ φ Ω t| ≤ Ω * √(strainD φ Ω t) / 100 ∧
      |deriv (strainD φ Ω) t / (2 * strainD φ Ω t)| ≤ Ω * √(strainD φ Ω t) / 200 := by
  have L0 : 0 < L := by linarith
  have hd1 := h.d_ge t ht
  have hd2 := h.d_le t ht
  set d := strainD φ Ω t with hd
  have d0 : 0 < d := lt_of_lt_of_le (inv_pos.2 L0) hd1
  have hLc : L ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have d1' : d ≤ 1 := hd2.trans hLc
  have hs1 : √d ≤ 1 := Real.sqrt_le_one.2 d1'
  have hs0 : 0 < √d := Real.sqrt_pos.2 d0
  have hΩ := h.Ω_pos
  refine ⟨d0, d1', ?_, h.turn t ht, ?_, ?_, ?_⟩
  · calc L ^ c * d ≤ L ^ c * L ^ (-c) := by gcongr
      _ = 1 := by rw [← Real.rpow_add L0]; simp
  · calc Ω * √d ≤ L * 1 := mul_le_mul h.Ω_le hs1 hs0.le L0.le
      _ = L := mul_one L
  · rw [abs_mul, abs_of_pos hΩ]
    calc _ ≤ Ω * (√d / 100) := by gcongr; exact h.e₁_le t ht
      _ = _ := by ring
  · have h1 := h.d'_le t ht
    rw [← hd] at h1
    have h32 : d ^ (3 / 2 : ℝ) = d * √d := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add d0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h32] at h1
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- The pointwise estimate of the energy in the proof of (i). -/
theorem energy_bound {ρ E1 X d x1 x2 e2 : ℝ} (hρ : 0 ≤ ρ) (hd : 0 < d)
    (h1 : |E1| ≤ ρ / 100) (h2 : |e2| ≤ 1 / 100) (hX : |X| ≤ ρ / 200) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {w : ℝ} (hw : w ^ 2 = d) :
    |2 * s * (E1 * x1 ^ 2 + ρ * w * e2 * x1 * x2 - d * E1 * x2 ^ 2) + 2 * d * X * x2 ^ 2| ≤
      ρ / 25 * (x1 ^ 2 + d * x2 ^ 2) := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 hX
  have p1 : |E1 * x1 ^ 2| ≤ ρ / 100 * x1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x1)]; gcongr
  have p2 : |ρ * w * e2 * x1 * x2| ≤ ρ / 200 * (x1 ^ 2 + d * x2 ^ 2) := by
    have e : ρ * w * e2 * x1 * x2 = ρ * e2 * (x1 * (w * x2)) := by ring
    have q : |x1 * (w * x2)| ≤ (x1 ^ 2 + d * x2 ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x1 + w * x2), sq_nonneg (x1 - w * x2)]
    have q0 : 0 ≤ (x1 ^ 2 + d * x2 ^ 2) / 2 := (abs_nonneg _).trans q
    rw [e, abs_mul, abs_mul, abs_of_nonneg hρ]
    calc _ ≤ ρ * (1 / 100) * ((x1 ^ 2 + d * x2 ^ 2) / 2) := by gcongr
      _ = _ := by ring
  have p3 : |d * E1 * x2 ^ 2| ≤ ρ / 100 * (d * x2 ^ 2) := by
    have e : d * E1 * x2 ^ 2 = E1 * (d * x2 ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ d * x2 ^ 2)]; gcongr
  have p4 : |2 * d * X * x2 ^ 2| ≤ ρ / 100 * (d * x2 ^ 2) := by
    have e : 2 * d * X * x2 ^ 2 = X * (2 * (d * x2 ^ 2)) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (d * x2 ^ 2))]
    calc _ ≤ ρ / 200 * (2 * (d * x2 ^ 2)) := by gcongr
      _ = _ := by ring
  have hx1 : 0 ≤ ρ * x1 ^ 2 := by positivity
  have hx2 : 0 ≤ ρ * (d * x2 ^ 2) := by positivity
  have p5 : |E1 * x1 ^ 2 + ρ * w * e2 * x1 * x2 - d * E1 * x2 ^ 2| ≤
      ρ / 100 * x1 ^ 2 + ρ / 200 * (x1 ^ 2 + d * x2 ^ 2) + ρ / 100 * (d * x2 ^ 2) :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) p3)
  have p6 : |2 * s * (E1 * x1 ^ 2 + ρ * w * e2 * x1 * x2 - d * E1 * x2 ^ 2)| ≤
      2 * (ρ / 100 * x1 ^ 2 + ρ / 200 * (x1 ^ 2 + d * x2 ^ 2) + ρ / 100 * (d * x2 ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
    have := abs_nonneg (E1 * x1 ^ 2 + ρ * w * e2 * x1 * x2 - d * E1 * x2 ^ 2)
    nlinarith
  refine (abs_add_le _ _).trans ((add_le_add p6 p4).trans ?_)
  nlinarith

/-- The estimates of the phase, after (4.1). -/
theorem phase_bounds {ρ E1 X a b e2 : ℝ} (hρ : 0 ≤ ρ) (h1 : |E1| ≤ ρ / 100) (h2 : |e2| ≤ 1 / 100)
    (hX : |X| ≤ ρ / 200) (hq : 0 < a ^ 2 + b ^ 2) :
    |(a * (ρ * a + E1 * b - X * b) - (-(E1 * a) - ρ * (1 + e2) * b) * b) / (a ^ 2 + b ^ 2) - ρ| ≤
        ρ / 20 ∧
      |(a * (-(E1 * a) - ρ * (1 + e2) * b) + b * (ρ * a + E1 * b - X * b)) / (a ^ 2 + b ^ 2)| ≤
        ρ / 50 := by
  have q : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have r1 : |ρ * e2 * b ^ 2| ≤ ρ / 100 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg hb2]
    calc _ ≤ ρ * (1 / 100) * (a ^ 2 + b ^ 2) := by gcongr; linarith
      _ = _ := by ring
  have r2 : |E1 * (a * b)| ≤ ρ / 200 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul]
    calc _ ≤ ρ / 100 * ((a ^ 2 + b ^ 2) / 2) := by gcongr
      _ = _ := by ring
  have r3 : |X * (a * b)| ≤ ρ / 400 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul]
    calc _ ≤ ρ / 200 * ((a ^ 2 + b ^ 2) / 2) := by gcongr
      _ = _ := by ring
  have r4 : |E1 * (b ^ 2 - a ^ 2)| ≤ ρ / 100 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul]
    have : |b ^ 2 - a ^ 2| ≤ a ^ 2 + b ^ 2 := by rw [abs_le]; constructor <;> linarith
    gcongr
  have r5 : |ρ * e2 * (a * b)| ≤ ρ / 200 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    calc _ ≤ ρ * (1 / 100) * ((a ^ 2 + b ^ 2) / 2) := by gcongr
      _ = _ := by ring
  have r6 : |X * b ^ 2| ≤ ρ / 200 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul, abs_of_nonneg hb2]
    gcongr; linarith
  have hρq : 0 ≤ ρ * (a ^ 2 + b ^ 2) := by positivity
  constructor
  · have e : (a * (ρ * a + E1 * b - X * b) - (-(E1 * a) - ρ * (1 + e2) * b) * b) / (a ^ 2 + b ^ 2) - ρ =
        (ρ * e2 * b ^ 2 + E1 * (a * b) + E1 * (a * b) - X * (a * b)) / (a ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add r1 r2)) r2)) r3).trans ?_)
    nlinarith
  · have e : (a * (-(E1 * a) - ρ * (1 + e2) * b) + b * (ρ * a + E1 * b - X * b)) =
        E1 * (b ^ 2 - a ^ 2) - ρ * e2 * (a * b) - X * b ^ 2 := by ring
    rw [e, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add r4 r5)) r6).trans ?_)
    nlinarith

/-- The times of the pulses in Lemma 4.1. -/
theorem exists_times (hL : 2 ≤ L) (hc0 : 0 < c) {M : ℝ} (h : Rotates φ t₀ t₁ L c M Ω) {ta tb tB : ℝ}
    (h0 : t₀ < ta) (h1 : tb < t₁) (htB : tB ∈ Icc ta tb) {Ψ : Fin 2 → Fin 2 → SF ℝ ℝ}
    (hode : ∀ t ∈ Icc ta tb, ∀ i j, d1 (Ψ i j) t = ∑ l, Dmat φ i l t * Ψ l j t)
    (hinit : ∀ i j, Ψ i j tB = if i = j then 1 else 0)
    (hdet : ∀ t, Ψ 0 0 t * Ψ 1 1 t - Ψ 0 1 t * Ψ 1 0 t = 1) {σ : ℝ → ℝ}
    (hσ : ∀ t, HasDerivAt σ (Ω * √(strainD φ Ω t)) t) (hspan : 4 * N + 9 / 2 ≤ σ tB - σ ta) :
    ∃ τ : ℕ → ℝ, τ (2 * N) = tB ∧ ta + 1 / L ≤ τ 0 ∧ (∀ j < 2 * N, τ j + 1 / L ≤ τ (j + 1)) ∧
      (∀ i < N, L ^ c / 2 * (Ψ 1 1 (τ (2 * i + 1)) ^ 2 + Ψ 0 1 (τ (2 * i + 1)) ^ 2) ≤
        Ψ 1 1 (τ (2 * i)) ^ 2 + Ψ 0 1 (τ (2 * i)) ^ 2) ∧
      ∀ i < N, L ^ c / 2 * (Ψ 1 1 (τ (2 * i + 1)) ^ 2 + Ψ 0 1 (τ (2 * i + 1)) ^ 2) ≤
        Ψ 1 1 (τ (2 * i + 2)) ^ 2 + Ψ 0 1 (τ (2 * i + 2)) ^ 2 := by
  classical
  have L0 : 0 < L := by linarith
  have hΩ := h.Ω_pos
  set d := strainDS φ Ω with hd
  have hdc : ⇑d = strainD φ Ω := rfl
  have hcb := fun t (ht : t ∈ Icc t₀ t₁) => coeff_bounds hL hc0 h ht
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set U : Set ℝ := Ioo t₀ t₁ with hU
  have hUI : U ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self
  have hI : Icc ta tb ⊆ U := fun t ht => ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩
  have hdU : ∀ t ∈ U, 0 < d t := fun t ht => (hcb t (hUI ht)).1
  -- the curve `a + ib`
  set a : ℝ → ℝ := fun t => Ψ 1 1 t with ha
  set b : ℝ → ℝ := fun t => -Ψ 0 1 t / √(d t) with hb
  set a' : ℝ → ℝ := fun t => d1 (Ψ 1 1) t with ha'
  set b' : ℝ → ℝ := fun t => -d1 (Ψ 0 1) t / √(d t) + Ψ 0 1 t * (d1 d t / (2 * √(d t))) / d t with hb'
  have hda : ∀ t, HasDerivAt a (a' t) t := fun t => (Ψ 1 1).hasDerivAt t
  have hdb : ∀ t ∈ U, HasDerivAt b (b' t) t := by
    intro t ht
    have hdt := hdU t ht
    have hs := Real.sqrt_pos.2 hdt
    have h2 := (((Ψ 0 1).hasDerivAt t).neg).div ((d.hasDerivAt t).sqrt hdt.ne') hs.ne'
    refine h2.congr_deriv ?_
    have e : √(d t) ^ 2 = d t := Real.sq_sqrt hdt.le
    simp only [hb', Pi.neg_apply, e]
    field_simp
    rw [e]; ring
  have hq : ∀ t ∈ U, 0 < a t ^ 2 + b t ^ 2 := by
    intro t ht
    have hdt := hdU t ht
    have hs := Real.sqrt_pos.2 hdt
    by_contra hc
    have ha0 : a t = 0 := by nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
    have hb0 : b t = 0 := by nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
    have h01 : Ψ 0 1 t = 0 := by
      simp only [hb, div_eq_zero_iff, neg_eq_zero, hs.ne', or_false] at hb0
      exact hb0
    have := hdet t
    rw [show Ψ 1 1 t = 0 from ha0, h01] at this
    norm_num at this
  set T : ℝ → ℝ := fun t => (a t * b' t - a' t * b t) / (a t ^ 2 + b t ^ 2) with hT
  set B : ℝ → ℝ := fun t => (a t * a' t + b t * b' t) / (a t ^ 2 + b t ^ 2) with hB
  have cs : ContinuousOn (fun t => √(d t)) U := (by fun_prop : Continuous fun t => √(d t)).continuousOn
  have cs0 : ∀ t ∈ U, √(d t) ≠ 0 := fun t ht => (Real.sqrt_pos.2 (hdU t ht)).ne'
  have ca : ContinuousOn a U := (Ψ 1 1).continuous.continuousOn
  have ca' : ContinuousOn a' U := (d1 (Ψ 1 1)).continuous.continuousOn
  have cb : ContinuousOn b U := (Ψ 0 1).continuous.neg.continuousOn.div cs cs0
  have cb' : ContinuousOn b' U :=
    (((d1 (Ψ 0 1)).continuous.neg.continuousOn).div cs cs0).add
      (((Ψ 0 1).continuous.continuousOn.mul ((d1 d).continuous.continuousOn.div
        (continuousOn_const.mul cs) fun t ht => mul_ne_zero two_ne_zero (cs0 t ht))).div
          d.continuous.continuousOn fun t ht => (hdU t ht).ne')
  have cq : ContinuousOn (fun t => a t ^ 2 + b t ^ 2) U := (ca.pow 2).add (cb.pow 2)
  have cT : ContinuousOn T U := ((ca.mul cb').sub (ca'.mul cb)).div cq fun t ht => (hq t ht).ne'
  have cB : ContinuousOn B U := ((ca.mul ca').add (cb.mul cb')).div cq fun t ht => (hq t ht).ne'
  obtain ⟨Θ, β, hΘ0, hβ0, hder, hpol⟩ := exists_phase isOpen_Ioo ordConnected_Ioo (hI htB)
    (a := a) (b := b) (T := T) (B := B)
    (fun t ht => (hda t).congr_deriv (polar_identities (hq t ht)).1)
    (fun t ht => (hdb t ht).congr_deriv (polar_identities (hq t ht)).2) cT cB
    (by simp [ha, hinit]) (by simp [hb, hinit])
  -- the bounds after (4.1)
  have hbounds : ∀ t ∈ Icc ta tb, |T t - Ω * √(d t)| ≤ Ω * √(d t) / 20 ∧ |B t| ≤ Ω * √(d t) / 50 := by
    intro t ht
    have htU := hI ht
    have hdt := hdU t htU
    have hs := Real.sqrt_pos.2 hdt
    have hs2 : √(d t) * √(d t) = d t := Real.mul_self_sqrt hdt.le
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hcb t (hUI htU)
    obtain ⟨k1, k2, k3, k4⟩ := Dmat_eq φ hΩ.ne' t
    have h01 : Ψ 0 1 t = -(√(d t) * b t) := by simp only [hb]; field_simp
    have ea : a' t = -(Ω * strainE₁ φ Ω t * a t) - Ω * √(d t) * (1 + strainE₂ φ Ω t) * b t := by
      simp only [ha', hode t ht, Fin.sum_univ_two, k3, k4, h01, ha]; ring
    have eb : b' t = Ω * √(d t) * a t + Ω * strainE₁ φ Ω t * b t - d1 d t / (2 * d t) * b t := by
      simp only [hb', hode t ht, Fin.sum_univ_two, k1, k2, h01, ← hdc, ha]
      field_simp
      linear_combination (2 * Ω * Ψ 1 1 t * d t) * hs2.symm
    have := phase_bounds (ρ := Ω * √(d t)) (E1 := Ω * strainE₁ φ Ω t) (X := d1 d t / (2 * d t))
      (a := a t) (b := b t) (e2 := strainE₂ φ Ω t) (by positivity) b6 (h.e₂_le t (hUI htU))
      (by rw [d1_apply]; exact b7) (hq t htU)
    simp only [hT, hB]
    rw [ea, eb]
    exact this
  -- monotonicity
  have hincΘ : ∀ {x y : ℝ}, x ∈ Icc ta tb → y ∈ Icc ta tb → x ≤ y →
      19 / 20 * (σ y - σ x) ≤ Θ y - Θ x ∧ Θ y - Θ x ≤ 21 / 20 * (σ y - σ x) ∧
      β y - β x ≤ (σ y - σ x) / 50 ∧ -(σ y - σ x) / 50 ≤ β y - β x := by
    intro x y hx hy hxy
    have hbb := fun t ht => abs_le.1 (hbounds t ht).1
    have hbB := fun t ht => abs_le.1 (hbounds t ht).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := sub_le_of_deriv_le (f := fun t => 19 / 20 * σ t) (g := Θ)
        (fun t _ => (hσ t).const_mul (19 / 20)) (fun t ht => (hder t (hI ht)).1)
        (fun t ht => by have := (hbb t ht).1; rw [← hdc]; linarith) hx hy hxy
      linarith
    · have := sub_le_of_deriv_le (g := fun t => 21 / 20 * σ t) (f := Θ)
        (fun t ht => (hder t (hI ht)).1) (fun t _ => (hσ t).const_mul (21 / 20))
        (fun t ht => by have := (hbb t ht).2; rw [← hdc]; linarith) hx hy hxy
      linarith
    · have := sub_le_of_deriv_le (g := fun t => σ t / 50) (f := β)
        (fun t ht => (hder t (hI ht)).2) (fun t _ => (hσ t).div_const 50)
        (fun t ht => by have := (hbB t ht).2; rw [← hdc]; linarith) hx hy hxy
      linarith
    · have := sub_le_of_deriv_le (f := fun t => -(σ t / 50)) (g := β)
        (fun t _ => ((hσ t).div_const 50).neg) (fun t ht => (hder t (hI ht)).2)
        (fun t ht => by have := (hbB t ht).1; rw [← hdc]; linarith) hx hy hxy
      linarith
  have hincσ : ∀ {x y : ℝ}, x ∈ Icc ta tb → y ∈ Icc ta tb → x ≤ y →
      y - x ≤ σ y - σ x ∧ σ y - σ x ≤ L * (y - x) := by
    intro x y hx hy hxy
    constructor
    · exact sub_le_of_deriv_le (f := fun t => t) (f' := fun _ => 1) (fun t _ => hasDerivAt_id' t)
        (fun t _ => hσ t) (fun t ht => (hcb t (hUI (hI ht))).2.2.2.1) hx hy hxy
    · have := sub_le_of_deriv_le (g := fun t => L * t) (g' := fun _ => L) (fun t _ => hσ t)
        (fun t _ => by simpa using (hasDerivAt_id' t).const_mul L)
        (fun t ht => (hcb t (hUI (hI ht))).2.2.2.2.1) hx hy hxy
      linarith
  have mta : ta ∈ Icc ta tb := ⟨le_rfl, htB.1.trans htB.2⟩
  have hsubB : Icc ta tB ⊆ Icc ta tb := Icc_subset_Icc le_rfl htB.2
  have hπ1 := Real.pi_gt_three
  have hπ2 := Real.pi_lt_d2
  have hΘa : Θ ta ≤ -(N * Real.pi) - 21 / 20 := by
    have h2 := (hincΘ mta htB htB.1).1
    rw [hΘ0] at h2
    nlinarith
  -- the times
  have hex : ∀ j : ℕ, j ≤ 2 * N → ∃ t ∈ Icc ta tB, Θ t = ((j : ℝ) - 2 * N) * (Real.pi / 2) := by
    intro j hj
    have hj' : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hcΘ : ContinuousOn Θ (Icc ta tB) := fun t ht =>
      (hder t (hI (hsubB ht))).1.continuousAt.continuousWithinAt
    refine intermediate_value_Icc htB.1 hcΘ ⟨?_, ?_⟩
    · nlinarith
    · rw [hΘ0]; nlinarith
  choose! τ hτ1 hτ2 using hex
  have hτm : ∀ j ≤ 2 * N, τ j ∈ Icc ta tb := fun j hj => hsubB (hτ1 j hj)
  have hσmono : ∀ {x y : ℝ}, x ∈ Icc ta tb → y ∈ Icc ta tb → Θ x < Θ y → x < y := by
    intro x y hx hy hxy
    by_contra hc
    have h2 := (hincΘ hy hx (not_lt.1 hc)).1
    have h3 := (hincσ hy hx (not_lt.1 hc)).1
    linarith [not_lt.1 hc]
  have hstep : ∀ j < 2 * N, Θ (τ (j + 1)) - Θ (τ j) = Real.pi / 2 := by
    intro j hj
    rw [hτ2 _ (by omega), hτ2 _ (by omega)]; push_cast; ring
  have hgap : ∀ j < 2 * N, τ j < τ (j + 1) := fun j hj =>
    hσmono (hτm j (by omega)) (hτm (j + 1) (by omega)) (by linarith [hstep j hj])
  have hlast : τ (2 * N) = tB := by
    have h2 := hτ2 (2 * N) le_rfl
    push_cast at h2
    rw [sub_self, zero_mul] at h2
    have h3 := hτ1 (2 * N) le_rfl
    by_contra hne
    have h4 : τ (2 * N) < tB := lt_of_le_of_ne h3.2 hne
    have h5 := (hincΘ (hτm _ le_rfl) htB h4.le).1
    have h6 := (hincσ (hτm _ le_rfl) htB h4.le).1
    rw [h2, hΘ0] at h5
    linarith
  -- the values of `κ`
  have hκ : ∀ t ∈ Icc ta tb, Ψ 1 1 t ^ 2 + Ψ 0 1 t ^ 2 =
      Real.exp (2 * β t) * (Real.cos (Θ t) ^ 2 + d t * Real.sin (Θ t) ^ 2) := by
    intro t ht
    have hdt := hdU t (hI ht)
    have hs := Real.sqrt_pos.2 hdt
    have hs2 : √(d t) ^ 2 = d t := Real.sq_sqrt hdt.le
    obtain ⟨p1, p2⟩ := hpol t (hI ht)
    have h01 : Ψ 0 1 t = -(√(d t) * b t) := by simp only [hb]; field_simp
    have h11 : Ψ 1 1 t = a t := rfl
    have he : Real.exp (2 * β t) = Real.exp (β t) ^ 2 := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [h01, h11, p1, p2, he]
    linear_combination (Real.exp (β t) ^ 2 * Real.sin (Θ t) ^ 2) * hs2
  have heven : ∀ i ≤ N, Ψ 1 1 (τ (2 * i)) ^ 2 + Ψ 0 1 (τ (2 * i)) ^ 2 = Real.exp (2 * β (τ (2 * i))) := by
    intro i hi
    have e1 : Θ (τ (2 * i)) = ((i : ℤ) - (N : ℤ) : ℤ) * Real.pi := by
      rw [hτ2 _ (by omega)]; push_cast; ring
    have e2 : Real.sin (Θ (τ (2 * i))) = 0 := by rw [e1]; exact Real.sin_int_mul_pi _
    have e3 : Real.cos (Θ (τ (2 * i))) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Θ (τ (2 * i)))
      rw [e2] at this; linarith
    rw [hκ _ (hτm _ (by omega)), e2, e3]; ring
  have hodd : ∀ i < N, L ^ c * (Ψ 1 1 (τ (2 * i + 1)) ^ 2 + Ψ 0 1 (τ (2 * i + 1)) ^ 2) ≤
      Real.exp (2 * β (τ (2 * i + 1))) := by
    intro i hi
    have e1 : Θ (τ (2 * i + 1)) = Real.pi / 2 + ((i : ℤ) - (N : ℤ) : ℤ) * Real.pi := by
      rw [hτ2 _ (by omega)]; push_cast; ring
    have e2 : Real.cos (Θ (τ (2 * i + 1))) = 0 := by
      rw [e1, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]; simp
    have e3 : Real.sin (Θ (τ (2 * i + 1))) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Θ (τ (2 * i + 1)))
      rw [e2] at this; linarith
    have hm := hτm (2 * i + 1) (by omega)
    have h3 := (hcb _ (hUI (hI hm))).2.2.1
    rw [hκ _ hm, e2, e3, ← hdc] at *
    have he := Real.exp_pos (2 * β (τ (2 * i + 1)))
    calc _ = Real.exp (2 * β (τ (2 * i + 1))) * (L ^ c * d (τ (2 * i + 1))) := by ring
      _ ≤ Real.exp (2 * β (τ (2 * i + 1))) * 1 := by gcongr
      _ = _ := mul_one _
  have hβstep : ∀ j < 2 * N, |β (τ (j + 1)) - β (τ j)| ≤ 1 / 25 := by
    intro j hj
    obtain ⟨i1, i2, i3, i4⟩ := hincΘ (hτm j (by omega)) (hτm (j + 1) (by omega)) (hgap j hj).le
    rw [hstep j hj] at i1
    rw [abs_le]; constructor <;> linarith
  have hexp2 : Real.exp (2 / 25) ≤ 2 := by
    have h2 : Real.exp (2 / 25) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
    have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have h4 := Real.exp_one_lt_d9
    have h5 := Real.exp_pos (1 / 2)
    nlinarith
  have hratio : ∀ x y : ℝ, |x - y| ≤ 1 / 25 → Real.exp (2 * x) ≤ 2 * Real.exp (2 * y) := by
    intro x y hxy
    have h2 := (abs_le.1 hxy).2
    calc Real.exp (2 * x) ≤ Real.exp (2 / 25 + 2 * y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (2 / 25) * Real.exp (2 * y) := Real.exp_add _ _
      _ ≤ _ := by gcongr
  refine ⟨τ, hlast, ?_, ?_, ?_, ?_⟩
  · have m0 := hτm 0 (by omega)
    have h2 := hτ2 0 (by omega)
    push_cast at h2
    have h3 := (hincΘ mta m0 m0.1).2.1
    have h4 := (hincσ mta m0 m0.1).2
    have h5 : 1 ≤ L * (τ 0 - ta) := by nlinarith
    have h6 : 1 / L ≤ τ 0 - ta := by rw [div_le_iff₀ L0]; linarith
    linarith
  · intro j hj
    have h3 := (hincΘ (hτm j (by omega)) (hτm (j + 1) (by omega)) (hgap j hj).le).2.1
    rw [hstep j hj] at h3
    have h4 := (hincσ (hτm j (by omega)) (hτm (j + 1) (by omega)) (hgap j hj).le).2
    have h5 : 1 ≤ L * (τ (j + 1) - τ j) := by nlinarith
    have h6 : 1 / L ≤ τ (j + 1) - τ j := by rw [div_le_iff₀ L0]; linarith
    linarith
  · intro i hi
    have h2 := hodd i hi
    have h3 := hratio _ _ (hβstep (2 * i) (by omega))
    rw [heven i hi.le]
    linarith
  · intro i hi
    have h2 := hodd i hi
    have h3 := hratio _ _ (by rw [abs_sub_comm]; exact hβstep (2 * i + 1) (by omega))
    have h4 := heven (i + 1) hi
    rw [show 2 * (i + 1) = 2 * i + 2 by ring] at h4
    rw [h4]
    linarith

/-- **Lemma 4.1.** -/
theorem exists_linFlow (hL : 2 ≤ L) (hc0 : 0 < c) (hN : Real.exp (N + 1) ≤ L) (hlt : t₀ < t₁)
    (h : Rotates φ t₀ t₁ L c (4 * N + 6) Ω) :
    ∃ (ta tb : ℝ) (τ : ℕ → ℝ) (Ψ : Fin 2 → Fin 2 → SF ℝ ℝ), LinFlow L c N t₀ t₁ φ ta tb τ Ψ := by
  classical
  have L0 : 0 < L := by linarith
  have hΩ := h.Ω_pos
  set d := strainDS φ Ω with hd
  have hdc : ⇑d = strainD φ Ω := rfl
  set ρ : ℝ → ℝ := fun t => Ω * √(d t) with hρ
  have hρc : Continuous ρ := by fun_prop
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => by positivity
  have hcb := fun t (ht : t ∈ Icc t₀ t₁) => coeff_bounds hL hc0 h ht
  -- the phase as a new time
  set σ : ℝ → ℝ := fun t => ∫ x in t₀..t, ρ x with hσ
  have hσd : ∀ t, HasDerivAt σ (ρ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hρc.intervalIntegrable _ _)
      hρc.stronglyMeasurable.stronglyMeasurableAtFilter hρc.continuousAt
  have hσ0 : σ t₀ = 0 := intervalIntegral.integral_same
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσd t).continuousAt
  have hinc : ∀ {x y : ℝ}, x ∈ Icc t₀ t₁ → y ∈ Icc t₀ t₁ → x ≤ y →
      y - x ≤ σ y - σ x ∧ σ y - σ x ≤ L * (y - x) := by
    intro x y hx hy hxy
    constructor
    · exact sub_le_of_deriv_le (f := fun t => t) (f' := fun _ => 1) (fun t _ => hasDerivAt_id' t)
        (fun t _ => hσd t) (fun t ht => (hcb t ht).2.2.2.1) hx hy hxy
    · have := sub_le_of_deriv_le (g := fun t => L * t) (g' := fun _ => L) (fun t _ => hσd t)
        (fun t _ => by simpa using (hasDerivAt_id' t).const_mul L)
        (fun t ht => (hcb t ht).2.2.2.2.1) hx hy hxy
      linarith
  -- the new final time
  obtain ⟨tE, htE, hσE⟩ : ∃ tE ∈ Icc t₀ t₁, σ tE = 4 * N + 6 := by
    have := intermediate_value_Icc hlt.le hσc.continuousOn
    exact this ⟨by rw [hσ0]; positivity, h.turns⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have mem0 : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hlt.le⟩
  have hE1 := hinc mem0 htE htE.1
  rw [hσE, hσ0, sub_zero] at hE1
  have hinvL : 0 < 1 / (4 * L) := by positivity
  have hLinv : L * (1 / (4 * L)) = 1 / 4 := by field_simp
  have hlen : 5 * (1 / L) < tE - t₀ := by
    have h1 : 6 / L ≤ tE - t₀ := by
      rw [div_le_iff₀ L0]; nlinarith [hE1.2]
    have h2 : 5 * (1 / L) < 6 / L := by
      rw [mul_one_div]; exact div_lt_div_of_pos_right (by norm_num) L0
    linarith
  have hL4 : 1 / L = 4 * (1 / (4 * L)) := by field_simp
  set ta := t₀ + 1 / (4 * L) with hta
  set tb := tE - 1 / (4 * L) with htb
  have mta : ta ∈ Icc t₀ t₁ := ⟨by linarith, by linarith [htE.2]⟩
  have mtb : tb ∈ Icc t₀ t₁ := ⟨by linarith, by linarith [htE.2]⟩
  have hab : ta < tb := by linarith
  have hσa : σ ta ≤ 1 / 4 := by
    have := (hinc mem0 mta (by linarith)).2
    rw [hσ0, sub_zero, show ta - t₀ = 1 / (4 * L) by rw [hta]; ring, hLinv] at this
    exact this
  have hσb : 4 * N + 6 - 1 / 4 ≤ σ tb := by
    have := (hinc mtb htE (by linarith)).2
    rw [hσE, show tE - tb = 1 / (4 * L) by rw [htb]; ring, hLinv] at this
    linarith
  -- the time of the collision
  obtain ⟨tB, htB, hσB⟩ : ∃ tB ∈ Icc ta tb, σ tB = σ tb - 1 := by
    have := intermediate_value_Icc hab.le hσc.continuousOn
    exact this ⟨by linarith, by linarith⟩
  have hIsub : Icc ta tb ⊆ Icc t₀ t₁ := Icc_subset_Icc (by linarith) (by linarith [htE.2])
  have mtB := hIsub htB
  -- the cut-off in time
  set η : SF ℝ ℝ := ⟨fun t => Real.smoothTransition (4 * L * (t - t₀)) *
      Real.smoothTransition (4 * L * (tE - t)),
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))⟩
    with hη
  have hη1 : ∀ t ∈ Icc ta tb, η t = 1 := by
    intro t ht
    have e1 : 1 ≤ 4 * L * (t - t₀) := by
      have : 1 / (4 * L) ≤ t - t₀ := by linarith [ht.1]
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have e2 : 1 ≤ 4 * L * (tE - t) := by
      have : 1 / (4 * L) ≤ tE - t := by linarith [ht.2]
      rw [div_le_iff₀ (by positivity)] at this; linarith
    change Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2, one_mul]
  have hη0 : ∀ t, t ≤ t₀ ∨ tE ≤ t → η t = 0 := by
    intro t ht
    change Real.smoothTransition _ * Real.smoothTransition _ = 0
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * L * (t - t₀)) (by nlinarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * L * (tE - t)) (by nlinarith), mul_zero]
  have hηm : ∀ t, 0 ≤ η t ∧ η t ≤ 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      by
        have a1 := Real.smoothTransition.le_one (4 * L * (t - t₀))
        have a2 := Real.smoothTransition.le_one (4 * L * (tE - t))
        have a3 := Real.smoothTransition.nonneg (4 * L * (t - t₀))
        have a4 := Real.smoothTransition.nonneg (4 * L * (tE - t))
        change Real.smoothTransition _ * Real.smoothTransition _ ≤ 1
        nlinarith⟩
  -- the matrix
  obtain ⟨Ψ, hode, hinit⟩ := exists_fundamental (fun i j => η * Dmat φ i j) tB
  have hode' : ∀ t i j, d1 (Ψ i j) t = η t * ∑ l, Dmat φ i l t * Ψ l j t := by
    intro t i j
    rw [hode, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [coe_mul, Pi.mul_apply]; ring
  have hdet : ∀ t, Ψ 0 0 t * Ψ 1 1 t - Ψ 0 1 t * Ψ 1 0 t = 1 :=
    det_const hode hinit fun t => by
      simp only [coe_mul, Pi.mul_apply]
      have := Dmat_trace φ t
      linear_combination η t * this
  have hD := fun t => Dmat_eq φ hΩ.ne' t
  have hE : Icc t₀ tE ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl htE.2
  -- (i), the bounds
  have hbd1 : ∀ t ∈ Icc t₀ tE, ∀ j, Ψ 0 j t ^ 2 + d t * Ψ 1 j t ^ 2 ≤ L := by
    intro t ht j
    set En : ℝ → ℝ := fun t => Ψ 0 j t ^ 2 + d t * Ψ 1 j t ^ 2 with hEn
    have hEd : ∀ t ∈ Icc t₀ tE, HasDerivAt En (2 * η t * (Ω * strainE₁ φ Ω t * Ψ 0 j t ^ 2 +
        ρ t * √(d t) * strainE₂ φ Ω t * Ψ 0 j t * Ψ 1 j t -
        d t * (Ω * strainE₁ φ Ω t) * Ψ 1 j t ^ 2) +
        2 * d t * (d1 d t / (2 * d t)) * Ψ 1 j t ^ 2) t := by
      intro t ht
      have hdt : 0 < d t := (hcb t (hE ht)).1
      have h1 := (((Ψ 0 j).hasDerivAt t).pow 2).add ((d.hasDerivAt t).mul (((Ψ 1 j).hasDerivAt t).pow 2))
      refine h1.congr_deriv ?_
      obtain ⟨k1, k2, k3, k4⟩ := hD t
      have hs : √(d t) * √(d t) = d t := Real.mul_self_sqrt hdt.le
      simp only [hode', Fin.sum_univ_two, k1, k2, k3, k4, ← hdc, hρ, Pi.pow_apply]
      field_simp
      push_cast
      linear_combination (-2 * η t * Ω * strainE₂ φ Ω t * Ψ 0 j t * Ψ 1 j t) * hs
    have hmem : tB ∈ Icc t₀ tE := ⟨mtB.1, by linarith [htB.2]⟩
    have h2 := le_exp_of_abs_deriv_le (σ := fun t => σ t / 25) (σ' := fun t => ρ t / 25) hmem hEd
      (fun t _ => (hσd t).div_const 25) (fun t ht => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hcb t (hE ht)
        exact energy_bound (hρ0 t) b1 b6 (h.e₂_le t (hE ht)) (by rw [d1_apply]; exact b7)
          (hηm t).1 (hηm t).2 (Real.sq_sqrt b1.le))
      (fun t ht => by have := (hcb t (hE ht)).1; simp only [hEn]; rw [hdc]; positivity) t ht
    have h3 : En tB ≤ 1 := by
      have hdB := (hcb tB mtB).2.1
      have hdB0 := (hcb tB mtB).1
      simp only [hEn, hinit]
      fin_cases j
      · simp
      · rw [← hdc] at hdB
        simpa using hdB
    have h4 : |σ t / 25 - σ tB / 25| ≤ N + 1 := by
      have s1 : 0 ≤ σ t := by
        have := (hinc mem0 (hE ht) ht.1).1; rw [hσ0] at this; linarith [ht.1]
      have s2 : σ t ≤ 4 * N + 6 := by
        have := (hinc (hE ht) htE ht.2).1; rw [hσE] at this; linarith [ht.2]
      have s3 : 0 ≤ σ tB := by
        have := (hinc mem0 mtB mtB.1).1; rw [hσ0] at this; linarith [mtB.1]
      have s4 : σ tB ≤ 4 * N + 6 := by
        have := (hinc mtB htE hmem.2).1; rw [hσE] at this; linarith [hmem.2]
      rw [abs_le]; constructor <;> linarith
    have h5 : 0 ≤ En tB := by
      have := (hcb tB mtB).1; simp only [hEn]; rw [hdc]; positivity
    calc En t ≤ En tB * Real.exp |σ t / 25 - σ tB / 25| := h2
      _ ≤ 1 * Real.exp (N + 1) := mul_le_mul h3 (Real.exp_le_exp.2 h4) (Real.exp_pos _).le zero_le_one
      _ ≤ L := by rw [one_mul]; exact hN
  have hbd2 : ∀ t ∈ Icc t₀ tE, ∀ i j, |Ψ i j t| ≤ L := by
    intro t ht i j
    have h1 := hbd1 t ht j
    obtain ⟨b1, b2, -⟩ := hcb t (hE ht)
    have b3 : L⁻¹ ≤ d t := h.d_ge t (hE ht)
    have hx := sq_nonneg (Ψ 0 j t)
    have hy : 0 ≤ d t * Ψ 1 j t ^ 2 := by rw [hdc]; positivity
    refine abs_le_of_sq_le_sq ?_ L0.le
    fin_cases i
    · change Ψ 0 j t ^ 2 ≤ L ^ 2
      nlinarith
    · change Ψ 1 j t ^ 2 ≤ L ^ 2
      have h2 : L⁻¹ * Ψ 1 j t ^ 2 ≤ L :=
        (mul_le_mul_of_nonneg_right b3 (sq_nonneg _)).trans (by linarith)
      rw [inv_mul_le_iff₀ L0] at h2
      nlinarith
  have hbd : ∀ t i j, |Ψ i j t| ≤ L := by
    intro t i j
    rcases lt_or_ge t t₀ with ht | ht
    · rw [eq_of_d1_eq_zero (Ψ i j) (a := t) (b := t₀)
        (fun x hx => by rw [hode', hη0 x (Or.inl hx.2), zero_mul]) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩]
      exact hbd2 t₀ ⟨le_rfl, htE.1⟩ i j
    · rcases le_or_gt t tE with ht' | ht'
      · exact hbd2 t ⟨ht, ht'⟩ i j
      · rw [eq_of_d1_eq_zero (Ψ i j) (a := tE) (b := t)
          (fun x hx => by rw [hode', hη0 x (Or.inr hx.1), zero_mul]) ⟨ht'.le, le_rfl⟩ ⟨le_rfl, ht'.le⟩]
        exact hbd2 tE ⟨htE.1, le_rfl⟩ i j
  have hode1 : ∀ t ∈ Icc ta tb, ∀ i j, d1 (Ψ i j) t = ∑ l, Dmat φ i l t * Ψ l j t := by
    intro t ht i j; rw [hode', hη1 t ht, one_mul]
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := exists_times (N := N) hL hc0 h (by linarith : t₀ < ta)
    (by linarith [htE.2] : tb < t₁) htB hode1 hinit hdet hσd (by linarith)
  have hgapb : 1 / L ≤ tb - tB := by
    have := (hinc mtB mtb htB.2).2
    rw [div_le_iff₀ L0]; linarith
  exact ⟨ta, tb, τ, Ψ, by linarith, by linarith [htE.2], hode1, fun i j => by rw [h1]; exact hinit i j,
    hbd, hdet, h2, h3, by rw [h1]; linarith, by linarith [hE1.1], h4, h5⟩

end Main

end MHD
