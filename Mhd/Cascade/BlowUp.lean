/-
Blow-up of the vorticity and of the current (Section 2.4 of the paper).
-/
import Mhd.Cascade.Sequence
import Mhd.Cascade.Stream

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

theorem lap_congr {a b : SF3 ℝ} {p : Pt 3} (h : ⇑a =ᶠ[𝓝 p] ⇑b) : lap a p = lap b p := by
  have h1 := (pdw_congr_of_eventuallyEq h [1, 1]).eq_of_nhds
  have h2 := (pdw_congr_of_eventuallyEq h [2, 2]).eq_of_nhds
  exact congrArg₂ (· + ·) h1 h2

theorem lap_add (a b : SF3 ℝ) : lap (a + b) = lap a + lap b := by simp only [lap, map_add]; ring

theorem lap_sub (a b : SF3 ℝ) : lap (a - b) = lap a - lap b := by simp only [lap, map_sub]; ring

theorem isOpen_not_inBall (ρ : ℝ) : IsOpen {p : Pt 3 | ¬ InBall ρ p} := by
  have : IsClosed {p : Pt 3 | InBall ρ p} := isClosed_le (by fun_prop) continuous_const
  exact this.isOpen_compl

theorem InBall.abs_le {ρ : ℝ} (h0 : 0 ≤ ρ) {p : Pt 3} (h : InBall ρ p) : |p 1| ≤ ρ ∧ |p 2| ≤ ρ := by
  have h1 : p 1 ^ 2 + p 2 ^ 2 ≤ ρ ^ 2 := h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 2)]) h0,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) h0⟩

namespace Casc

variable {K : StepConsts} {A0 : ℕ → ℝ} {S : ℕ → St} (h : Casc K A0 S)

include h

/-- The vorticity is at least `L_n` at some point, for the times `t ≥ b_{n+1}`. -/
theorem vorticity_large {n m : ℕ} (hm : n + 1 ≤ m) {t : ℝ}
    (ht : t ∈ Icc (S (n + 1)).b (S (n + 1)).e) :
    ∃ x y : ℝ, |x| ≤ 3 ∧ |y| ≤ 3 ∧ (S n).L ≤ |lap (S m).φ ![t, x, y]| := by
  have l0 := h.L_pos n
  have l1 := h.L_pos (n + 1)
  have l2 := h.L_two (n + 1)
  have hle : (S n).L ≤ (S (n + 1)).L := h.L_mono (Nat.le_succ n)
  set x : ℝ := 1 / (2 * (S (n + 1)).L) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 4 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set p : Pt 3 := ![t, x, 0] with hp
  have hin : InBall (1 / (S (n + 1)).L) p := by
    change x ^ 2 + 0 ^ 2 ≤ _
    have : x ≤ 1 / (S (n + 1)).L := one_div_le_one_div_of_le l1 (by linarith)
    nlinarith
  have hout : ¬ InBall (1 / (4 * (S (n + 1)).L)) p := by
    change ¬ (x ^ 2 + 0 ^ 2 ≤ _)
    push Not
    have h1 : 1 / (4 * (S (n + 1)).L) < x := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h2 : 0 < 1 / (4 * (S (n + 1)).L) := by positivity
    nlinarith
  have hin' : InBall (1 / (S n).L) p := hin.mono (by positivity) (one_div_le_one_div_of_le l0 hle)
  have ht' : p 0 ∈ Icc (S n).b (S n).e :=
    ⟨(h.b_lt n).le.trans ht.1, ht.2.trans (h.e_le n)⟩
  refine ⟨x, 0, by rw [abs_of_pos hx0]; linarith, by norm_num, ?_⟩
  have e1 : lap (S m).φ p = lap (S (n + 1)).φ p := by
    refine lap_congr ?_
    filter_upwards [(isOpen_not_inBall _).mem_nhds hout] with q hq
    exact h.φ_stable hm (Or.inr hq)
  obtain ⟨w₀, hw0, hw⟩ := (h.inv n).pump.core_φ
  obtain ⟨w₁, hw1, hw'⟩ := (h.next n).layer.core_φ
  have e2 : lap (S (n + 1)).φ p = w₀ + w₁ := by
    have : lap (S (n + 1)).φ = lap (S n).φ + lap ((S (n + 1)).φ - (S n).φ) := by
      rw [lap_sub]; ring
    rw [this, coe_add, Pi.add_apply, hw p ht' hin', hw' p ht hin]
  change (S n).L ≤ |lap (S m).φ p|
  rw [e1, e2]
  exact (by linarith : (S n).L ≤ w₀ + w₁).trans (le_abs_self _)

/-- The current is at least `L_n` at some point, for the times `t ≥ b_{n+1}`. -/
theorem current_large {n m : ℕ} (hm : n + 1 ≤ m) {t : ℝ}
    (ht : t ∈ Icc (S (n + 1)).b (S (n + 1)).e) (hte : t < (S n).e) :
    ∃ x y : ℝ, |x| ≤ 3 ∧ |y| ≤ 3 ∧ (S n).L ≤ |lap (S m).ψ ![t, x, y]| := by
  have l0 := h.L_pos n
  have l1 := h.L_pos (n + 1)
  obtain ⟨p, hpt, hout, hL⟩ := (h.next n).layer.current t ht
  set δ : SF3 ℝ := (S (n + 1)).ψ - (S n).ψ with hδ
  have hsupp : p ∈ tsupport (⇑δ) := by
    by_contra hc
    have h1 : ⇑δ =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ) := by
      filter_upwards [(isClosed_tsupport (⇑δ)).isOpen_compl.mem_nhds hc] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    rw [lap_congr h1] at hL
    simp [lap] at hL
    linarith
  have hin := ((h.next n).layer.supp_ψ hsupp).2
  have hin' : p 1 ^ 2 + p 2 ^ 2 < (1 / (S n).L) ^ 2 := by
    refine lt_of_le_of_lt hin ?_
    have h1 : 1 / (4 * (S n).L) < 1 / (S n).L := one_div_lt_one_div_of_lt l0 (by linarith)
    have h2 : 0 < 1 / (4 * (S n).L) := by positivity
    nlinarith
  have habs := hin.abs_le (by positivity)
  have hsmall : 1 / (4 * (S n).L) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith [h.L_two n]
  have hpe : p = ![t, p 1, p 2] := by
    ext i; fin_cases i
    · exact hpt
    · rfl
    · rfl
  refine ⟨p 1, p 2, habs.1.trans hsmall, habs.2.trans hsmall, ?_⟩
  rw [← hpe]
  have e0 : lap (S n).ψ p = 0 := by
    have h1 : ⇑(S n).ψ =ᶠ[𝓝 p] ⇑(0 : SF3 ℝ) := by
      have o1 : IsOpen {q : Pt 3 | (S n).b < q 0} := isOpen_lt continuous_const (continuous_apply 0)
      have o2 : IsOpen {q : Pt 3 | q 0 < (S n).e} := isOpen_lt (continuous_apply 0) continuous_const
      have o3 : IsOpen {q : Pt 3 | q 1 ^ 2 + q 2 ^ 2 < (1 / (S n).L) ^ 2} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [o1.mem_nhds (show (S n).b < p 0 by rw [hpt]; exact (h.b_lt n).trans_le ht.1),
        o2.mem_nhds (show p 0 < (S n).e by rw [hpt]; exact hte), o3.mem_nhds hin'] with q q1 q2 q3
      exact (h.inv n).pump.core_ψ q ⟨le_of_lt q1, le_of_lt q2⟩ (le_of_lt q3)
    rw [lap_congr h1]; simp [lap]
  have e1 : lap (S m).ψ p = lap (S (n + 1)).ψ p := by
    refine lap_congr ?_
    have hout' : ¬ InBall (1 / (4 * (S (n + 1)).L)) p := fun h1 => hout
      (h1.mono (by positivity) (one_div_le_one_div_of_le l1 (by linarith)))
    filter_upwards [(isOpen_not_inBall _).mem_nhds hout'] with q hq
    exact h.ψ_stable hm (Or.inr hq)
  have e2 : lap (S (n + 1)).ψ p = lap δ p := by
    rw [hδ, lap_sub, coe_sub, Pi.sub_apply, e0, sub_zero]
  rw [e1, e2]
  exact hL

end Casc

/-- From a lower bound at one point to the supremum norm of the curl. -/
theorem le_supNorm_curl {a : SF3 ℝ} (ha : SuppX a) {t x y C : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (h : C ≤ |lap a ![t, x, y]|) : ENNReal.ofReal C ≤ supNorm (curl (perp (perx a) t)) := by
  have h1 : curl (perp (perx a) t) (x, y) = lap a ![t, x, y] := by
    rw [curl_perp, perx_lap ha, perx_eq_self ha.lap (by simpa using hx) (by simpa using hy)]
  refine le_trans (ENNReal.ofReal_le_ofReal h) ?_
  rw [← h1]
  exact le_iSup (fun z => ENNReal.ofReal |curl (perp (perx a) t) z|) (x, y)

end MHD
