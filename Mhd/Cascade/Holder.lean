/-
Uniform bounds in Hölder spaces (Section 2.4 of the paper): the `C^α` norm of the layer added in step
`n` is at most `3 L_{n+1}^{-(1-α) + 4/k_n}`, and these numbers are summable for every `α < 1`.
-/
import Mhd.Cascade.Sequence
import Mhd.Cascade.Stream

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem HolderBound.mono {α C C' : ℝ} (hC : C ≤ C') {v : ℝ × ℝ → ℝ × ℝ} (h : HolderBound α C v) :
    HolderBound α C' v :=
  ⟨fun x => (h.1 x).trans hC, fun x y => (h.2 x y).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem HolderBound.add {α C C' : ℝ} {v v' : ℝ × ℝ → ℝ × ℝ} (h : HolderBound α C v)
    (h' : HolderBound α C' v') : HolderBound α (C + C') (v + v') := by
  refine ⟨fun x => (norm_add_le _ _).trans (add_le_add (h.1 x) (h'.1 x)), fun x y => ?_⟩
  have e : (v + v') x - (v + v') y = (v x - v y) + (v' x - v' y) := by
    simp only [Pi.add_apply]; abel
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 x y) (h'.2 x y))

/-- Interpolation: a function bounded by `a` with derivatives bounded by `b`. -/
theorem interp {α a b d Δ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h0 : 0 ≤ Δ) (h1 : Δ ≤ 2 * a) (h2 : Δ ≤ 2 * b * d) :
    Δ ≤ (2 * a) ^ (1 - α) * (2 * b) ^ α * d ^ α := by
  have e : Δ = Δ ^ (1 - α) * Δ ^ α := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, Real.zero_rpow (by linarith [hα.2]), zero_mul]
    · rw [← Real.rpow_add h]; simp
  rw [e, mul_assoc, ← Real.mul_rpow (by positivity) hd]
  have h3 : 0 ≤ 2 * a := h0.trans h1
  refine mul_le_mul (Real.rpow_le_rpow h0 h1 (by linarith [hα.2]))
    (Real.rpow_le_rpow h0 h2 hα.1.le) (Real.rpow_nonneg h0 _) (Real.rpow_nonneg h3 _)

/-- The constant of one layer. -/
def holderConst (α a b : ℝ) : ℝ := a + (2 * a) ^ (1 - α) * (2 * b) ^ α

theorem holderConst_nonneg {α a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ holderConst α a b := by
  unfold holderConst
  have := Real.rpow_nonneg (by linarith : 0 ≤ 2 * a) (1 - α)
  have := Real.rpow_nonneg (by linarith : 0 ≤ 2 * b) α
  positivity

theorem holderConst_mono {α a b a' b' : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') : holderConst α a b ≤ holderConst α a' b' := by
  unfold holderConst
  have h1 : (2 * a) ^ (1 - α) ≤ (2 * a') ^ (1 - α) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [hα.2])
  have h2 : (2 * b) ^ α ≤ (2 * b') ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα.1.le
  have h3 : 0 ≤ (2 * b) ^ α := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ (2 * a') ^ (1 - α) := Real.rpow_nonneg (by linarith) _
  exact add_le_add haa (mul_le_mul h1 h2 h3 h4)

theorem abs_sub_le_two_mul {g : SF3 ℝ} {t b : ℝ} (hb : 0 ≤ b)
    (h1 : ∀ p : Pt 3, p 0 = t → |SF.pd 1 g p| ≤ b) (h2 : ∀ p : Pt 3, p 0 = t → |SF.pd 2 g p| ≤ b)
    (x y : ℝ × ℝ) : |g ![t, x.1, x.2] - g ![t, y.1, y.2]| ≤ 2 * b * ‖x - y‖ := by
  have e1 : |g ![t, x.1, x.2] - g ![t, y.1, x.2]| ≤ b * |x.1 - y.1| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun s => g ![t, s, x.2]) (f' := fun s => SF.pd 1 g ![t, s, x.2]) (s := univ) (C := b)
      (x := y.1) (y := x.1) (fun s _ => (hasDerivAt_pd1 g t s x.2).hasDerivWithinAt)
      (fun s _ => h1 _ rfl) convex_univ (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have e2 : |g ![t, y.1, x.2] - g ![t, y.1, y.2]| ≤ b * |x.2 - y.2| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun s => g ![t, y.1, s]) (f' := fun s => SF.pd 2 g ![t, y.1, s]) (s := univ) (C := b)
      (x := y.2) (y := x.2) (fun s _ => (hasDerivAt_pd2 g t y.1 s).hasDerivWithinAt)
      (fun s _ => h2 _ rfl) convex_univ (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have n1 : |x.1 - y.1| ≤ ‖x - y‖ := norm_fst_le (x - y)
  have n2 : |x.2 - y.2| ≤ ‖x - y‖ := norm_snd_le (x - y)
  calc _ ≤ |g ![t, x.1, x.2] - g ![t, y.1, x.2]| + |g ![t, y.1, x.2] - g ![t, y.1, y.2]| :=
        abs_sub_le _ _ _
    _ ≤ b * ‖x - y‖ + b * ‖x - y‖ := by
        refine add_le_add (e1.trans ?_) (e2.trans ?_) <;> gcongr
    _ = _ := by ring

/-- The Hölder bound for the velocity of one layer. -/
theorem holderBound_layer {α a b t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {g : SF3 ℝ} (hg : SuppX g)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ i : Fin 3, i ≠ 0 → ∀ p : Pt 3, p 0 = t → |SF.pd i g p| ≤ a)
    (h2 : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → ∀ p : Pt 3, p 0 = t → |SF.pd i (SF.pd j g) p| ≤ b) :
    HolderBound α (holderConst α a b) (perp (perx g) t) := by
  have c0 : 0 ≤ (2 * a) ^ (1 - α) * (2 * b) ^ α := by positivity
  have hc : ∀ i : Fin 3, i ≠ 0 → (∀ x : ℝ × ℝ, |SF.pd i (perx g) ![t, x.1, x.2]| ≤ a) ∧
      ∀ x y : ℝ × ℝ, |SF.pd i (perx g) ![t, x.1, x.2] - SF.pd i (perx g) ![t, y.1, y.2]| ≤
        (2 * a) ^ (1 - α) * (2 * b) ^ α * ‖x - y‖ ^ α := by
    intro i hi
    have b1 : ∀ p : Pt 3, p 0 = t → |SF.pd i (perx g) p| ≤ a := by
      intro p hp
      rw [perx_pd hg]
      exact norm_per_le (hg.pd i) (fun q hq => h1 i hi q hq) hp
    have b2 : ∀ j : Fin 3, j ≠ 0 → ∀ p : Pt 3, p 0 = t → |SF.pd j (SF.pd i (perx g)) p| ≤ b := by
      intro j hj p hp
      rw [perx_pd hg, perx_pd (hg.pd i)]
      exact norm_per_le ((hg.pd i).pd j) (fun q hq => h2 j i hj hi q hq) hp
    refine ⟨fun x => b1 _ rfl, fun x y => ?_⟩
    refine interp hα hb (norm_nonneg _) (abs_nonneg _) ?_
      (abs_sub_le_two_mul hb (b2 1 (by decide)) (b2 2 (by decide)) x y)
    calc _ ≤ |SF.pd i (perx g) ![t, x.1, x.2]| + |SF.pd i (perx g) ![t, y.1, y.2]| := abs_sub _ _
      _ ≤ a + a := add_le_add (b1 _ rfl) (b1 _ rfl)
      _ = _ := by ring
  obtain ⟨p1, q1⟩ := hc 1 (by decide)
  obtain ⟨p2, q2⟩ := hc 2 (by decide)
  constructor
  · intro x
    refine le_trans ?_ (le_add_of_nonneg_right c0)
    refine norm_prod_le_iff.2 ⟨?_, p1 x⟩
    change |(-SF.pd 2 (perx g)) ![t, x.1, x.2]| ≤ a
    rw [coe_neg, Pi.neg_apply, abs_neg]; exact p2 x
  · intro x y
    have hx : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hx)
    refine norm_prod_le_iff.2 ⟨?_, q1 x y⟩
    change |(-SF.pd 2 (perx g)) ![t, x.1, x.2] - (-SF.pd 2 (perx g)) ![t, y.1, y.2]| ≤ _
    rw [coe_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact q2 x y

theorem perp_add (a b : SF3 ℝ) (t : ℝ) : perp (a + b) t = perp a t + perp b t := by
  funext x
  refine Prod.ext ?_ ?_
  · simp [perp, vec]; ring
  · simp [perp, vec]

namespace Casc

variable {K : StepConsts} {A0 : ℕ → ℝ} {S : ℕ → St} (h : Casc K A0 S)

include h

/-- `L_n ≤ L_{n+1}^{1/k_n}`. -/
theorem L_le_rpow (n : ℕ) : (S n).L ≤ (S (n + 1)).L ^ (1 / ((S n).k : ℝ)) := by
  have hk2 := (h.inv n).k2
  have hk : (0 : ℝ) < (S n).k := by
    have : 0 < (S n).k := by omega
    exact_mod_cast this
  have l0 := h.L_pos n
  have h1 : (S n).L ^ (S n).k ≤ (S (n + 1)).L := by
    rw [(h.next n).L_eq]
    exact pow_le_pow_right₀ (by linarith [h.L_two n]) (h.Q_ge n)
  calc (S n).L = ((S n).L ^ (S n).k) ^ (1 / ((S n).k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul l0.le, mul_one_div_cancel hk.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)

/-- The constants `A_1, A_2` of the layers are absorbed by a small power of the scale. -/
theorem A_le (n : ℕ) {j : ℕ} (hj : j ≤ 2) :
    K.A (S n).k (S n).c j ≤ (S (n + 1)).L ^ (1 / ((S n).k : ℝ)) := by
  refine le_trans ?_ (h.L_le_rpow n)
  have h1 := A_le_BB (K := K) h.A0_ge (h.inv n).k2 (h.inv n).cC j
  have h2 := (Lbar_facts (K := K) h.A0_ge (S n).k).2.2 j (by omega)
  have h3 := one_le_BB (K := K) h.A0_ge j (S n).k
  linarith [(h.inv n).L_ge]

/-- The bounds of the first and second derivatives of the layers. -/
theorem layer_bounds (n : ℕ) {δ : SF3 ℝ}
    (hδ : ∀ w : List (Fin 3), 1 ≤ w.length → w.length ≤ 2 → ∀ p : Pt 3, p 0 ≤ (S (n + 1)).e →
      |pdw w δ p| ≤ K.A (S n).k (S n).c w.length *
        (S (n + 1)).L ^ ((1 + 1 / ((S n).k : ℝ)) * w.length - 2 + 1 / ((S n).k : ℝ))) :
    (∀ i : Fin 3, ∀ p : Pt 3, p 0 ≤ (S (n + 1)).e →
      |SF.pd i δ p| ≤ (S (n + 1)).L ^ (-1 + 3 / ((S n).k : ℝ))) ∧
    ∀ i j : Fin 3, ∀ p : Pt 3, p 0 ≤ (S (n + 1)).e →
      |SF.pd i (SF.pd j δ) p| ≤ (S (n + 1)).L ^ (4 / ((S n).k : ℝ)) := by
  have l0 := h.L_pos (n + 1)
  have key : ∀ (j : ℕ) (e e' : ℝ), j ≤ 2 → 1 / ((S n).k : ℝ) + e = e' →
      K.A (S n).k (S n).c j * (S (n + 1)).L ^ e ≤ (S (n + 1)).L ^ e' := by
    intro j e e' hj he
    rw [← he, Real.rpow_add l0]
    exact mul_le_mul_of_nonneg_right (h.A_le n hj) (Real.rpow_nonneg l0.le _)
  constructor
  · intro i p hp
    refine (hδ [i] (by simp) (by simp) p hp).trans (key 1 _ _ (by norm_num) ?_)
    simp only [List.length_singleton, Nat.cast_one]; ring
  · intro i j p hp
    refine (hδ [i, j] (by simp) (by simp) p hp).trans (key 2 _ _ le_rfl ?_)
    simp only [List.length_cons, List.length_nil]; push_cast; ring

/-- The Hölder constant of the layer `n`. -/
theorem holderConst_layer_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    holderConst α ((S (n + 1)).L ^ (-1 + 3 / ((S n).k : ℝ))) ((S (n + 1)).L ^ (4 / ((S n).k : ℝ))) ≤
      3 * (S (n + 1)).L ^ (-(1 - α) + 4 / ((S n).k : ℝ)) := by
  have l0 := h.L_pos (n + 1)
  have l1 : 1 ≤ (S (n + 1)).L := by linarith [h.L_two (n + 1)]
  have hk : (0 : ℝ) < (S n).k := by
    have := (h.inv n).k2
    have : 0 < (S n).k := by omega
    exact_mod_cast this
  have hk' : 0 < 1 / ((S n).k : ℝ) := by positivity
  have e3 : 3 / ((S n).k : ℝ) = 3 * (1 / ((S n).k : ℝ)) := by ring
  have e4 : 4 / ((S n).k : ℝ) = 4 * (1 / ((S n).k : ℝ)) := by ring
  unfold holderConst
  have h1 : (S (n + 1)).L ^ (-1 + 3 / ((S n).k : ℝ)) ≤
      (S (n + 1)).L ^ (-(1 - α) + 4 / ((S n).k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le l1 (by rw [e3, e4]; linarith [hα.1])
  have h2 : (2 * (S (n + 1)).L ^ (-1 + 3 / ((S n).k : ℝ))) ^ (1 - α) *
      (2 * (S (n + 1)).L ^ (4 / ((S n).k : ℝ))) ^ α ≤
      2 * (S (n + 1)).L ^ (-(1 - α) + 4 / ((S n).k : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg l0.le _),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg l0.le _), ← Real.rpow_mul l0.le,
      ← Real.rpow_mul l0.le]
    have e5 : (2 : ℝ) ^ (1 - α) * 2 ^ α = 2 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    calc _ = ((2 : ℝ) ^ (1 - α) * 2 ^ α) * ((S (n + 1)).L ^ ((-1 + 3 / ((S n).k : ℝ)) * (1 - α)) *
          (S (n + 1)).L ^ (4 / ((S n).k : ℝ) * α)) := by ring
      _ = 2 * (S (n + 1)).L ^ ((-1 + 3 / ((S n).k : ℝ)) * (1 - α) + 4 / ((S n).k : ℝ) * α) := by
          rw [e5, ← Real.rpow_add l0]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le l1 ?_) (by norm_num)
          rw [e3, e4]
          nlinarith [hα.1, hα.2, mul_pos hk' (sub_pos.2 hα.2)]
  linarith

theorem summable_holder {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Summable fun n => 3 * (S (n + 1)).L ^ (-(1 - α) + 4 / ((S n).k : ℝ)) := by
  refine Summable.mul_left 3 ?_
  set s : ℝ := (1 - α) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith [hα.2]
  have hr : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : Summable fun n : ℕ => ((2 : ℝ) ^ (-s)) ^ n :=
    summable_geometric_of_lt_one (by positivity) hr
  refine Summable.of_norm_bounded_eventually_nat hgeo ?_
  have hk := h.tendsto_k.eventually_ge_atTop (Nat.ceil (4 / s) + 1)
  filter_upwards [hk] with n hn
  have l0 := h.L_pos (n + 1)
  have l1 : 1 ≤ (S (n + 1)).L := by linarith [h.L_two (n + 1)]
  have hkr : 4 / s ≤ (S n).k := by
    have h1 := Nat.le_ceil (4 / s)
    have h2 : (Nat.ceil (4 / s) : ℝ) ≤ (S n).k := by exact_mod_cast (by omega)
    linarith
  have hk0 : (0 : ℝ) < (S n).k := lt_of_lt_of_le (by positivity) hkr
  have h4 : 4 / ((S n).k : ℝ) ≤ s := by
    rw [div_le_iff₀ hk0]; rw [div_le_iff₀ hs0] at hkr; linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg l0.le _)]
  have hL : (2 : ℝ) ^ n ≤ (S (n + 1)).L :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans (h.L_ge (n + 1))
  calc _ ≤ (S (n + 1)).L ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le l1 (by rw [hs] at h4 ⊢; linarith)
    _ ≤ ((2 : ℝ) ^ n) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hL (by linarith)
    _ = ((2 : ℝ) ^ (-s)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]

/-- **Uniform Hölder bounds.** -/
theorem exists_holderBound {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : ∃ C : ℝ, ∀ (n : ℕ) (t : ℝ),
    (∀ m, t ≤ (S m).e) → HolderBound α C (perp (perx (S n).φ) t) ∧
      HolderBound α C (perp (perx (S n).ψ) t) := by
  set c : ℕ → ℝ := fun n => 3 * (S (n + 1)).L ^ (-(1 - α) + 4 / ((S n).k : ℝ)) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    have := Real.rpow_nonneg (h.L_pos (n + 1)).le (-(1 - α) + 4 / ((S n).k : ℝ))
    simp only [hc]; positivity
  have hsum : Summable c := h.summable_holder hα
  -- one layer
  have hlay : ∀ (n : ℕ) (t : ℝ), (∀ m, t ≤ (S m).e) → ∀ δ : SF3 ℝ, SuppX δ →
      (∀ w : List (Fin 3), 1 ≤ w.length → w.length ≤ 2 → ∀ p : Pt 3, p 0 ≤ (S (n + 1)).e →
        |pdw w δ p| ≤ K.A (S n).k (S n).c w.length *
          (S (n + 1)).L ^ ((1 + 1 / ((S n).k : ℝ)) * w.length - 2 + 1 / ((S n).k : ℝ))) →
      HolderBound α (c n) (perp (perx δ) t) := by
    intro n t ht δ hs hδ
    obtain ⟨b1, b2⟩ := h.layer_bounds n hδ
    have l0 := h.L_pos (n + 1)
    refine (holderBound_layer hα hs (Real.rpow_nonneg l0.le _) (Real.rpow_nonneg l0.le _)
      (fun i _ p hp => b1 i p (hp.le.trans (ht _))) fun i j _ _ p hp =>
        b2 i j p (hp.le.trans (ht _))).mono (h.holderConst_layer_le hα n)
  -- the initial pump
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ t, t ≤ (S 0).e → HolderBound α C₀ (perp (perx (S 0).φ) t) := by
    have hsz := (h.inv 0).size
    set a := 2 * BB K A0 1 (S 0).k * (S 0).L ^ (2 * 1 - 1)
    set b := 2 * BB K A0 2 (S 0).k * (S 0).L ^ (2 * 2 - 1)
    have p1 := one_le_BB (K := K) h.A0_ge 1 (S 0).k
    have p2 := one_le_BB (K := K) h.A0_ge 2 (S 0).k
    have l0 := h.L_pos 0
    refine ⟨holderConst α a b, fun t ht => holderBound_layer hα (h.suppX_φ 0) (by positivity)
      (by positivity) (fun i _ p hp => hsz [i] (by simp) p (hp.le.trans ht))
      fun i j _ _ p hp => hsz [i, j] (by simp) p (hp.le.trans ht)⟩
  refine ⟨max C₀ 0 + ∑' n, c n, fun n t ht => ?_⟩
  have hpart : ∀ n, HolderBound α (max C₀ 0 + ∑ j ∈ Finset.range n, c j) (perp (perx (S n).φ) t) ∧
      HolderBound α (max C₀ 0 + ∑ j ∈ Finset.range n, c j) (perp (perx (S n).ψ) t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa using (hC₀ t (ht 0)).mono (le_max_left C₀ 0), ?_⟩
      have h0 : (S 0).ψ = 0 := by obtain ⟨L, _, hL⟩ := h.init; rw [hL]
      have h1 : perp (perx (S 0).ψ) t = 0 := by
        have : perx (0 : SF3 ℝ) = 0 := by ext p; rw [perx_apply SuppX.zero]; rfl
        rw [h0, this]; funext x; simp [perp, vec]
      rw [h1]
      have hm : 0 ≤ max C₀ 0 := le_max_right _ _
      constructor
      · intro x; simp
      · intro x y
        simp only [Pi.zero_apply, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty, add_zero]
        exact mul_nonneg hm (Real.rpow_nonneg (norm_nonneg _) _)
    | succ n ih =>
      have sφ : SuppX ((S (n + 1)).φ - (S n).φ) := (h.suppX_φ (n + 1)).sub (h.suppX_φ n)
      have sψ : SuppX ((S (n + 1)).ψ - (S n).ψ) := (h.suppX_ψ (n + 1)).sub (h.suppX_ψ n)
      have e1 : perx (S (n + 1)).φ = perx (S n).φ + perx ((S (n + 1)).φ - (S n).φ) := by
        rw [← perx_add (h.suppX_φ n) sφ]; congr 1; ring
      have e2 : perx (S (n + 1)).ψ = perx (S n).ψ + perx ((S (n + 1)).ψ - (S n).ψ) := by
        rw [← perx_add (h.suppX_ψ n) sψ]; congr 1; ring
      rw [e1, e2, perp_add, perp_add, Finset.sum_range_succ, ← add_assoc]
      exact ⟨ih.1.add (hlay n t ht _ sφ fun w hw _ p hp => (h.next n).layer.size_φ w hw p hp),
        ih.2.add (hlay n t ht _ sψ fun w hw hw2 p hp => (h.next n).layer.size_ψ w hw hw2 p hp)⟩
  have hle : max C₀ 0 + ∑ j ∈ Finset.range n, c j ≤ max C₀ 0 + ∑' n, c n :=
    add_le_add le_rfl (hsum.sum_le_tsum _ fun j _ => hc0 j)
  exact ⟨(hpart n).1.mono hle, (hpart n).2.mono hle⟩

end Casc

end MHD
