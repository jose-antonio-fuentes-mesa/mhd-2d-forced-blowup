/-
Periodisation of functions `a(t, x)` which vanish for `|x|_∞ > 2`: the function on `ℝ × 𝕋²` which is
equal to `a` in the period cell centred at the origin.  It commutes with derivatives and products.
-/
import Mhd.Cascade.Periodic

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `a(t, x) = 0` if `|x₁| > 2` or `|x₂| > 2`. -/
def SuppX (a : SF3 𝕜) : Prop := ∀ p : Pt 3, (2 < |p 1| ∨ 2 < |p 2|) → a p = 0

theorem SuppX.zero : SuppX (0 : SF3 𝕜) := fun _ _ => rfl

theorem SuppX.add {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : SuppX (a + b) := fun p hp => by
  simp [ha p hp, hb p hp]

theorem SuppX.neg {a : SF3 𝕜} (ha : SuppX a) : SuppX (-a) := fun p hp => by simp [ha p hp]

theorem SuppX.sub {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : SuppX (a - b) := fun p hp => by
  simp [ha p hp, hb p hp]

theorem SuppX.mul_right {a : SF3 𝕜} (ha : SuppX a) (b : SF3 𝕜) : SuppX (a * b) := fun p hp => by
  simp [ha p hp]

theorem SuppX.mul_left {a : SF3 𝕜} (ha : SuppX a) (b : SF3 𝕜) : SuppX (b * a) := fun p hp => by
  simp [ha p hp]

theorem isOpen_outside : IsOpen {p : Pt 3 | 2 < |p 1| ∨ 2 < |p 2|} := by
  have h1 : IsOpen {p : Pt 3 | 2 < |p 1|} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 3)).abs
  have h2 : IsOpen {p : Pt 3 | 2 < |p 2|} :=
    isOpen_lt continuous_const (continuous_apply (2 : Fin 3)).abs
  exact h1.union h2

theorem SuppX.D {a : SF3 𝕜} (ha : SuppX a) (v : Pt 3) : SuppX (SF.D v a) := fun p hp => by
  have h : ⇑a =ᶠ[𝓝 p] ⇑(0 : SF3 𝕜) := by
    filter_upwards [isOpen_outside.mem_nhds hp] with q hq using ha q hq
  have := (D_congr_of_eventuallyEq h v).eq_of_nhds
  rw [this, map_zero]; rfl

theorem SuppX.pd {a : SF3 𝕜} (ha : SuppX a) (i : Fin 3) : SuppX (SF.pd i a) := ha.D _

theorem SuppX.lap {a : SF3 𝕜} (ha : SuppX a) : SuppX (lap a) :=
  ((ha.pd 1).pd 1).add ((ha.pd 2).pd 2)

theorem SuppX.br {a : SF3 𝕜} (ha : SuppX a) (b : SF3 𝕜) : SuppX (br a b) :=
  ((ha.pd 1).mul_right _).sub ((ha.pd 2).mul_right _)

theorem SuppX.FF {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : SuppX (FF a b) :=
  ((ha.lap.pd 0).add (ha.br _)).sub (hb.br _)

theorem SuppX.GG {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : SuppX (GG a b) :=
  (hb.pd 0).add (ha.br _)

/-- The representative of `s` modulo `2π` in `[-π, π]`. -/
def wrap (s : ℝ) : ℝ := s - 2 * π * round (s / (2 * π))

theorem wrap_add_two_pi (s : ℝ) : wrap (s + 2 * π) = wrap s := by
  have h : (s + 2 * π) / (2 * π) = s / (2 * π) + 1 := by field_simp
  rw [wrap, h, round_add_one, wrap]
  push_cast; ring

theorem abs_wrap_le (s : ℝ) : |wrap s| ≤ π := by
  have h := abs_sub_round (s / (2 * π))
  have hp := Real.pi_pos
  have : wrap s = 2 * π * (s / (2 * π) - round (s / (2 * π))) := by
    rw [wrap, mul_sub]; field_simp
  rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  nlinarith

theorem wrap_of_abs_le {s : ℝ} (h : |s| ≤ 3) : wrap s = s := by
  have hp := Real.pi_gt_three
  have : round (s / (2 * π)) = 0 := by
    rw [round_eq_zero_iff]
    have := abs_le.1 h
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  rw [wrap, this]; simp

/-- If `s` is at distance less than `2π - 2` from `2πm`, and `m` is not the integer used by `wrap`,
then both representatives have modulus larger than `2`. -/
theorem wrap_eq_or {s : ℝ} {m : ℤ} (h : |s - 2 * π * m| < 2 * π - 2) :
    wrap s = s - 2 * π * m ∨ (2 < |wrap s| ∧ 2 < |s - 2 * π * m|) := by
  have hp := Real.pi_gt_three
  by_cases hm : round (s / (2 * π)) = m
  · left; rw [wrap, hm]
  · right
    have hne : (1 : ℝ) ≤ |(round (s / (2 * π)) : ℝ) - m| := by
      have : (1 : ℤ) ≤ |round (s / (2 * π)) - m| := Int.one_le_abs (sub_ne_zero.2 hm)
      exact_mod_cast this
    have hd : s - 2 * π * m = wrap s + 2 * π * ((round (s / (2 * π)) : ℝ) - m) := by
      rw [wrap]; ring
    have h2 : 2 * π ≤ |2 * π * ((round (s / (2 * π)) : ℝ) - m)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      nlinarith
    have h3 := abs_wrap_le s
    have h4 : |2 * π * ((round (s / (2 * π)) : ℝ) - m)| ≤ |s - 2 * π * m| + |wrap s| := by
      rw [hd]
      have := abs_sub (wrap s + 2 * π * ((round (s / (2 * π)) : ℝ) - m)) (wrap s)
      simpa [add_sub_cancel_left] using this
    constructor <;> linarith

/-- The periodisation of a function, as a function. -/
def perFun (a : Pt 3 → 𝕜) (p : Pt 3) : 𝕜 := a ![p 0, wrap (p 1), wrap (p 2)]

/-- The translation used by `wrap` near the point `p`. -/
def shiftVec (p : Pt 3) : Pt 3 :=
  ![0, -(2 * π * round (p 1 / (2 * π))), -(2 * π * round (p 2 / (2 * π)))]

omit [RCLike 𝕜] in
theorem perFun_eq (a : Pt 3 → 𝕜) (p : Pt 3) : perFun a p = a (p + shiftVec p) := by
  rw [perFun]
  congr 1
  ext i
  fin_cases i <;> simp [shiftVec, wrap, sub_eq_add_neg]

theorem perFun_eventually {a : SF3 𝕜} (ha : SuppX a) (p₀ : Pt 3) :
    ∀ᶠ p in 𝓝 p₀, perFun (⇑a) p = a (p + shiftVec p₀) := by
  have hp := Real.pi_gt_three
  have key : ∀ j : Fin 3, ∀ᶠ p in 𝓝 p₀,
      |p j - 2 * π * (round (p₀ j / (2 * π)) : ℤ)| < 2 * π - 2 := by
    intro j
    have hc : Continuous fun p : Pt 3 => |p j - 2 * π * (round (p₀ j / (2 * π)) : ℤ)| := by fun_prop
    refine (hc.continuousAt).eventually_lt continuousAt_const ?_
    have := abs_wrap_le (p₀ j)
    rw [wrap] at this
    linarith
  filter_upwards [key 1, key 2] with p h1 h2
  have e : p + shiftVec p₀ = ![p 0, p 1 - 2 * π * (round (p₀ 1 / (2 * π)) : ℤ),
      p 2 - 2 * π * (round (p₀ 2 / (2 * π)) : ℤ)] := by
    ext i
    fin_cases i <;> simp [shiftVec, sub_eq_add_neg]
  rw [e, perFun]
  rcases wrap_eq_or h1 with h1' | ⟨h1', h1''⟩
  · rcases wrap_eq_or h2 with h2' | ⟨h2', h2''⟩
    · rw [h1', h2']
    · rw [ha _ (Or.inr (by simpa using h2')), ha _ (Or.inr (by simpa using h2''))]
  · rw [ha _ (Or.inl (by simpa using h1')), ha _ (Or.inl (by simpa using h1''))]

theorem contDiff_perFun {a : SF3 𝕜} (ha : SuppX a) : ContDiff ℝ ∞ (perFun (⇑a)) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  have h1 : ContDiffAt ℝ ∞ (fun p : Pt 3 => a (p + shiftVec p₀)) p₀ :=
    (a.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
  exact h1.congr_of_eventuallyEq (perFun_eventually ha p₀)

open Classical in
/-- The periodisation of a function which vanishes for `|x|_∞ > 2`. -/
def perx (a : SF3 𝕜) : SF3 𝕜 := if h : SuppX a then ⟨perFun (⇑a), contDiff_perFun h⟩ else 0

theorem perx_apply {a : SF3 𝕜} (ha : SuppX a) (p : Pt 3) :
    perx a p = a ![p 0, wrap (p 1), wrap (p 2)] := by
  rw [perx, dite_eq_left ha]; rfl

theorem perx_apply' {a : SF3 𝕜} (ha : SuppX a) (p : Pt 3) : perx a p = a (p + shiftVec p) := by
  rw [perx_apply ha]; exact perFun_eq (⇑a) p

theorem perx_eventually {a : SF3 𝕜} (ha : SuppX a) (p₀ : Pt 3) :
    ∀ᶠ p in 𝓝 p₀, perx a p = a (p + shiftVec p₀) := by
  filter_upwards [perFun_eventually ha p₀] with p hp
  rw [← hp, perx_apply ha, perFun]

/-- In the central part of the period cell nothing changes. -/
theorem perx_eq_self {a : SF3 𝕜} (ha : SuppX a) {p : Pt 3} (h1 : |p 1| ≤ 3) (h2 : |p 2| ≤ 3) :
    perx a p = a p := by
  rw [perx_apply ha, wrap_of_abs_le h1, wrap_of_abs_le h2]
  congr 1
  ext i; fin_cases i <;> rfl

theorem isPer_per (a : SF3 𝕜) : IsPer (perx a) := by
  by_cases ha : SuppX a
  · intro p
    rw [perx_apply ha, perx_apply ha, perx_apply ha]
    constructor
    · simp [wrap_add_two_pi]
    · simp [wrap_add_two_pi]
  · rw [perx, dite_eq_right ha]; exact IsPer.zero

theorem perx_add {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : perx (a + b) = perx a + perx b := by
  ext p; rw [perx_apply (ha.add hb), coe_add, Pi.add_apply, coe_add, Pi.add_apply, perx_apply ha,
    perx_apply hb]

theorem perx_sub {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : perx (a - b) = perx a - perx b := by
  ext p; rw [perx_apply (ha.sub hb), coe_sub, Pi.sub_apply, coe_sub, Pi.sub_apply, perx_apply ha,
    perx_apply hb]

theorem perx_mul {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : perx (a * b) = perx a * perx b := by
  ext p; rw [perx_apply (ha.mul_right b), coe_mul, Pi.mul_apply, coe_mul, Pi.mul_apply, perx_apply ha,
    perx_apply hb]

theorem perx_D {a : SF3 𝕜} (ha : SuppX a) (v : Pt 3) : SF.D v (perx a) = perx (SF.D v a) := by
  ext p₀
  have h1 : ⇑(perx a) =ᶠ[𝓝 p₀] fun p => a (p + shiftVec p₀) := perx_eventually ha p₀
  rw [D_apply, h1.fderiv_eq, fderiv_comp_add_right, perx_apply' (ha.D v)]
  rfl

theorem perx_pd {a : SF3 𝕜} (ha : SuppX a) (i : Fin 3) : SF.pd i (perx a) = perx (SF.pd i a) :=
  perx_D ha _

theorem perx_lap {a : SF3 𝕜} (ha : SuppX a) : lap (perx a) = perx (lap a) := by
  rw [lap, lap, perx_pd ha, perx_pd ha, perx_pd (ha.pd 1), perx_pd (ha.pd 2),
    perx_add ((ha.pd 1).pd 1) ((ha.pd 2).pd 2)]

theorem perx_br {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : br (perx a) (perx b) = perx (br a b) := by
  rw [br, br, perx_pd ha, perx_pd ha, perx_pd hb, perx_pd hb,
    perx_sub ((ha.pd 1).mul_right _) ((ha.pd 2).mul_right _), perx_mul (ha.pd 1) (hb.pd 2),
    perx_mul (ha.pd 2) (hb.pd 1)]

theorem perx_FF {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : FF (perx a) (perx b) = perx (FF a b) := by
  rw [FF, FF, perx_lap ha, perx_lap hb, perx_pd ha.lap, perx_br ha ha.lap, perx_br hb hb.lap,
    perx_sub ((ha.lap.pd 0).add (ha.br _)) (hb.br _), perx_add (ha.lap.pd 0) (ha.br _)]

theorem perx_GG {a b : SF3 𝕜} (ha : SuppX a) (hb : SuppX b) : GG (perx a) (perx b) = perx (GG a b) := by
  rw [GG, GG, perx_pd hb, perx_br ha hb, perx_add (hb.pd 0) (ha.br _)]

/-- Bounds for all points are inherited by the periodisation. -/
theorem norm_per_le {a : SF3 𝕜} (ha : SuppX a) {t C : ℝ} (h : ∀ p : Pt 3, p 0 = t → ‖a p‖ ≤ C)
    {p : Pt 3} (hp : p 0 = t) : ‖perx a p‖ ≤ C := by
  rw [perx_apply ha]; exact h _ (by simpa using hp)

end MHD
