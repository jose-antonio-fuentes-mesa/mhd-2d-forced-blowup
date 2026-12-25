/-
Section 2.5 of the paper: arbitrary initial data.  The given data are switched off by the forces before
the time `1/4`, when the solution of Theorem 1.1 still vanishes.
-/
import Mhd.Cascade.Main

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- A function of time equal to `1` for `t ≤ 1/8` and to `0` for `t ≥ 1/4`. -/
def etaS : SF ℝ ℝ := ⟨fun t => Real.smoothTransition (2 - 8 * t),
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))⟩

theorem etaS_apply (t : ℝ) : etaS t = Real.smoothTransition (2 - 8 * t) := rfl

theorem etaS_zero : etaS 0 = 1 := by
  rw [etaS_apply]; exact Real.smoothTransition.one_of_one_le (by norm_num)

theorem etaS_eq_zero {t : ℝ} (h : 1 / 4 ≤ t) : etaS t = 0 := by
  rw [etaS_apply]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem etaS_mem (t : ℝ) : 0 ≤ etaS t ∧ etaS t ≤ 1 := by
  rw [etaS_apply]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A smooth function of `x`, as a function of `(t, x)`. -/
def ofX (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ ∞ v) : SF3 ℝ :=
  ⟨fun p => v (p 1, p 2), hv.comp ((X 1).contDiff.prodMk (X 2).contDiff)⟩

theorem ofX_apply (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (t x y : ℝ) : ofX v hv ![t, x, y] = v (x, y) := rfl

theorem pd0_ofX (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ ∞ v) : SF.pd 0 (ofX v hv) = 0 := by
  ext p
  have e : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
  rw [e]
  have h1 := (hasDerivAt_pd0 (ofX v hv) (p 0) (p 1) (p 2)).deriv
  rw [← h1]
  change deriv (fun _ => v (p 1, p 2)) (p 0) = 0
  simp

theorem isPer_ofX {v : ℝ × ℝ → ℝ} {hv : ContDiff ℝ ∞ v} (h : Periodic2 v) : IsPer (ofX v hv) := by
  intro p
  have e : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
  rw [e, shift1, shift2, ofX_apply, ofX_apply, ofX_apply]
  exact h _ _

section Algebra

variable (a₁ a₂ b₁ b₂ : SF3 ℝ)

/-- One component of `∂ₜc + a·∇c - b·∇d`. -/
def resD (c d : SF3 ℝ) : SF3 ℝ :=
  SF.pd 0 c + (a₁ * SF.pd 1 c + a₂ * SF.pd 2 c) - (b₁ * SF.pd 1 d + b₂ * SF.pd 2 d)

variable {a₁ a₂ b₁ b₂}

theorem div_resD_induction (ha : SF.pd 1 a₁ + SF.pd 2 a₂ = 0) (hb : SF.pd 1 b₁ + SF.pd 2 b₂ = 0) :
    SF.pd 1 (resD a₁ a₂ b₁ b₂ b₁ a₁) + SF.pd 2 (resD a₁ a₂ b₁ b₂ b₂ a₂) = 0 := by
  have h1 : SF.pd 1 (resD a₁ a₂ b₁ b₂ b₁ a₁) + SF.pd 2 (resD a₁ a₂ b₁ b₂ b₂ a₂) =
      SF.pd 0 (SF.pd 1 b₁ + SF.pd 2 b₂) + a₁ * SF.pd 1 (SF.pd 1 b₁ + SF.pd 2 b₂) +
        a₂ * SF.pd 2 (SF.pd 1 b₁ + SF.pd 2 b₂) - b₁ * SF.pd 1 (SF.pd 1 a₁ + SF.pd 2 a₂) -
        b₂ * SF.pd 2 (SF.pd 1 a₁ + SF.pd 2 a₂) := by
    simp only [resD, map_add, map_sub, pd_mul]
    simp only [pd_comm 1 0, pd_comm 2 0, pd_comm 2 1]
    ring
  rw [h1, ha, hb]; simp

theorem resD_div (ha : SF.pd 1 a₁ + SF.pd 2 a₂ = 0) (hb : SF.pd 1 b₁ + SF.pd 2 b₂ = 0) (c d : SF3 ℝ) :
    resD a₁ a₂ b₁ b₂ c d = SF.pd 0 c + SF.pd 1 (a₁ * c - b₁ * d) + SF.pd 2 (a₂ * c - b₂ * d) := by
  have h1 : resD a₁ a₂ b₁ b₂ c d = SF.pd 0 c + SF.pd 1 (a₁ * c - b₁ * d) + SF.pd 2 (a₂ * c - b₂ * d) -
      c * (SF.pd 1 a₁ + SF.pd 2 a₂) + d * (SF.pd 1 b₁ + SF.pd 2 b₂) := by
    simp only [resD, map_sub, pd_mul]; ring
  rw [h1, ha, hb]; ring

theorem isPer_resD (h1 : IsPer a₁) (h2 : IsPer a₂) (h3 : IsPer b₁) (h4 : IsPer b₂) {c d : SF3 ℝ}
    (hc : IsPer c) (hd : IsPer d) : IsPer (resD a₁ a₂ b₁ b₂ c d) :=
  ((hc.pd 0).add ((h1.mul (hc.pd 1)).add (h2.mul (hc.pd 2)))).sub
    ((h3.mul (hd.pd 1)).add (h4.mul (hd.pd 2)))

theorem cellInt_resD (ha : SF.pd 1 a₁ + SF.pd 2 a₂ = 0) (hb : SF.pd 1 b₁ + SF.pd 2 b₂ = 0)
    (h1 : IsPer a₁) (h2 : IsPer a₂) (h3 : IsPer b₁) (h4 : IsPer b₂) {c d : SF3 ℝ}
    (hc : IsPer c) (hd : IsPer d) (t : ℝ) :
    cellInt (resD a₁ a₂ b₁ b₂ c d) t = cellInt (SF.pd 0 c) t := by
  rw [resD_div ha hb, cellInt_add, cellInt_add, cellInt_pd1 ((h1.mul hc).sub (h3.mul hd)),
    cellInt_pd2 ((h2.mul hc).sub (h4.mul hd)), add_zero, add_zero]

end Algebra

/-- The product of a function of time and a function of `x`. -/
theorem cellInt_lift_mul (c : SF ℝ ℝ) (U : SF3 ℝ) (t : ℝ) :
    cellInt (lift 0 c * U) t = c t * cellInt U t := by
  simp only [cellInt, coe_mul, Pi.mul_apply, lift_apply, Matrix.cons_val_zero]
  simp [intervalIntegral.integral_const_mul]

/-- A `C¹` periodic field is bounded in `C^α`. -/
theorem exists_holderBound_of_periodic {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ 1 v) (hp : Periodic2 v)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : ∃ C : ℝ, 0 ≤ C ∧ HolderBound α C v := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hv.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hv.continuous_fderiv one_ne_zero).continuousOn
  have hdp : Periodic2 (fderiv ℝ v) := by
    intro x y
    constructor
    · have h1 : (fun z : ℝ × ℝ => v (z + (2 * π, 0))) = v := by
        funext z
        rw [show z + (2 * π, 0) = (z.1 + 2 * π, z.2) by ext <;> simp]
        exact (hp z.1 z.2).1
      have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := v) (x := (x, y)) (2 * π, 0)
      rw [h1] at h2; simpa using h2.symm
    · have h1 : (fun z : ℝ × ℝ => v (z + (0, 2 * π))) = v := by
        funext z
        rw [show z + (0, 2 * π) = (z.1, z.2 + 2 * π) by ext <;> simp]
        exact (hp z.1 z.2).2
      have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := v) (x := (x, y)) (0, 2 * π)
      rw [h1] at h2; simpa using h2.symm
  have b1 : ∀ x, ‖v x‖ ≤ M1 := fun x => by
    obtain ⟨y, h1, h2, h3⟩ := hp.exists_cell x
    rw [h3]; exact hM1 y ⟨h1, h2⟩
  have b2 : ∀ x, ‖fderiv ℝ v x‖ ≤ M2 := fun x => by
    obtain ⟨y, h1, h2, h3⟩ := hdp.exists_cell x
    rw [h3]; exact hM2 y ⟨h1, h2⟩
  have m1 : 0 ≤ M1 := (norm_nonneg _).trans (b1 0)
  have m2 : 0 ≤ M2 := (norm_nonneg _).trans (b2 0)
  have c0 : 0 ≤ (2 * M1) ^ (1 - α) * (2 * M2) ^ α := by positivity
  refine ⟨M1 + (2 * M1) ^ (1 - α) * (2 * M2) ^ α, by positivity,
    fun x => (b1 x).trans (le_add_of_nonneg_right c0), fun x y => ?_⟩
  have h1 : ‖v x - v y‖ ≤ 2 * M1 := by
    calc _ ≤ ‖v x‖ + ‖v y‖ := norm_sub_le _ _
      _ ≤ M1 + M1 := add_le_add (b1 x) (b1 y)
      _ = _ := by ring
  have h2 : ‖v x - v y‖ ≤ 2 * M2 * ‖x - y‖ := by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v) (s := univ) (C := M2)
      (fun z _ => hv.differentiable one_ne_zero z) (fun z _ => b2 z) convex_univ (mem_univ y)
      (mem_univ x)
    have hn := norm_nonneg (x - y)
    nlinarith
  refine (interp hα m2 (norm_nonneg _) (norm_nonneg _) h1 h2).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left m1) (Real.rpow_nonneg (norm_nonneg _) _)

theorem HolderBound.smul {α C c : ℝ} (hc : |c| ≤ 1) {v : ℝ × ℝ → ℝ × ℝ} (h : HolderBound α C v) :
    HolderBound α C (c • v) := by
  have hc' : ‖c‖ ≤ 1 := hc
  constructor
  · intro x
    rw [Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans (h.1 x)
  · intro x y
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans (h.2 x y)

theorem SmoothOn.add {n : ℕ∞ω} {J : Set ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → ℝ × ℝ → E} (hu : SmoothOn n J u) (hv : SmoothOn n J v) :
    SmoothOn n J (fun t x => u t x + v t x) :=
  ⟨hu.1.add hv.1, fun t ht x y => ⟨congrArg₂ (· + ·) (hu.2 t ht x y).1 (hv.2 t ht x y).1,
    congrArg₂ (· + ·) (hu.2 t ht x y).2 (hv.2 t ht x y).2⟩⟩

theorem SmoothOn.sub {n : ℕ∞ω} {J : Set ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → ℝ × ℝ → E} (hu : SmoothOn n J u) (hv : SmoothOn n J v) :
    SmoothOn n J (fun t x => u t x - v t x) :=
  ⟨hu.1.sub hv.1, fun t ht x y => ⟨congrArg₂ (· - ·) (hu.2 t ht x y).1 (hv.2 t ht x y).1,
    congrArg₂ (· - ·) (hu.2 t ht x y).2 (hv.2 t ht x y).2⟩⟩

theorem smoothOn_vec {n : ℕ∞} (J : Set ℝ) {a b : SF3 ℝ} (ha : IsPer a) (hb : IsPer b) :
    SmoothOn n J (vec a b) :=
  ⟨((contDiff_vec a b).of_le (by exact_mod_cast le_top)).contDiffOn, fun t _ => periodic2_vec ha hb t⟩

theorem smoothOn_scal {n : ℕ∞} (J : Set ℝ) {a : SF3 ℝ} (ha : IsPer a) : SmoothOn n J (scal a) :=
  ⟨((contDiff_scal a).of_le (by exact_mod_cast le_top)).contDiffOn,
    fun t _ x y => ⟨ha.p1 t x y, ha.p2 t x y⟩⟩

theorem divg_add {v w : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (x : ℝ × ℝ) :
    divg (fun y => v y + w y) x = divg v x + divg w x := by
  have h1 := pd₁_add (F := fun y => (v y).1) (G := fun y => (w y).1) hv.fst hw.fst x
  have h2 := pd₂_add (F := fun y => (v y).2) (G := fun y => (w y).2) hv.snd hw.snd x
  simp only [divg, Prod.fst_add, Prod.snd_add]
  rw [h1, h2]; ring

theorem zeroMean_add {v w : ℝ × ℝ → ℝ × ℝ} (hv : Continuous v) (hw : Continuous w)
    (h1 : ZeroMean v) (h2 : ZeroMean w) : ZeroMean (fun x => v x + w x) := by
  constructor
  · have := cellI_add (F := fun x => (v x).1) (G := fun x => (w x).1) hv.fst hw.fst
    rw [show cellI (fun x => (v x).1) = 0 from h1.1, show cellI (fun x => (w x).1) = 0 from h2.1,
      add_zero] at this
    exact this
  · have := cellI_add (F := fun x => (v x).2) (G := fun x => (w x).2) hv.snd hw.snd
    rw [show cellI (fun x => (v x).2) = 0 from h1.2, show cellI (fun x => (w x).2) = 0 from h2.2,
      add_zero] at this
    exact this

/-- **Theorem 1.2 from the one-step proposition.** -/
theorem exists_blowup_solution_data (H : ∀ k, 2 ≤ k → OneStep k) (u₀ B₀ : ℝ × ℝ → ℝ × ℝ)
    (hu : ContDiff ℝ ∞ u₀) (hup : Periodic2 u₀) (hud : ∀ x, divg u₀ x = 0)
    (hB : ContDiff ℝ ∞ B₀) (hBp : Periodic2 B₀) (hBd : ∀ x, divg B₀ x = 0) :
    ∃ (T : ℝ) (f g u B : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ → ℝ × ℝ → ℝ), 0 < T ∧ T ≤ 2 ∧
      SmoothOn ∞ (Icc 0 T) f ∧ SmoothOn ∞ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, (∀ x, divg (f t) x = 0) ∧ ∀ x, divg (g t) x = 0) ∧
      (ZeroMean u₀ → ∀ t ∈ Icc 0 T, ZeroMean (f t)) ∧
      (ZeroMean B₀ → ∀ t ∈ Icc 0 T, ZeroMean (g t)) ∧
      IsSolution T f g u B p ∧ u 0 = u₀ ∧ B 0 = B₀ ∧
      SmoothOn ∞ (Ico 0 T) u ∧ SmoothOn ∞ (Ico 0 T) B ∧ SmoothOn ∞ (Ico 0 T) p ∧
      Tendsto (fun t => supNorm (curl (u t))) (𝓝[<] T) (𝓝 ⊤) ∧
      Tendsto (fun t => supNorm (curl (B t))) (𝓝[<] T) (𝓝 ⊤) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T, HolderBound α C (u t) ∧ HolderBound α C (B t) := by
  obtain ⟨T, f, g, u, B, p, T1, T2, sf, sg, hdiv, hmean, hsol, su, sB, sp, hearly, blu, blB, hol⟩ :=
    exists_blowup_solution H
  -- the switched data as elements of `SF3`
  set U₁ := ofX (fun x => (u₀ x).1) hu.fst with hU₁
  set U₂ := ofX (fun x => (u₀ x).2) hu.snd with hU₂
  set W₁ := ofX (fun x => (B₀ x).1) hB.fst with hW₁
  set W₂ := ofX (fun x => (B₀ x).2) hB.snd with hW₂
  have pU₁ : IsPer U₁ := isPer_ofX fun x y => ⟨congrArg Prod.fst (hup x y).1, congrArg Prod.fst (hup x y).2⟩
  have pU₂ : IsPer U₂ := isPer_ofX fun x y => ⟨congrArg Prod.snd (hup x y).1, congrArg Prod.snd (hup x y).2⟩
  have pW₁ : IsPer W₁ := isPer_ofX fun x y => ⟨congrArg Prod.fst (hBp x y).1, congrArg Prod.fst (hBp x y).2⟩
  have pW₂ : IsPer W₂ := isPer_ofX fun x y => ⟨congrArg Prod.snd (hBp x y).1, congrArg Prod.snd (hBp x y).2⟩
  set e : SF3 ℝ := lift 0 etaS with he
  have pe : IsPer e := fun p => ⟨by simp [he], by simp [he]⟩
  have e1 : SF.pd 1 e = 0 := pd_lift_ne (by decide) _
  have e2 : SF.pd 2 e = 0 := pd_lift_ne (by decide) _
  set a₁ := e * U₁ with ha₁
  set a₂ := e * U₂ with ha₂
  set b₁ := e * W₁ with hb₁
  set b₂ := e * W₂ with hb₂
  have pa₁ : IsPer a₁ := pe.mul pU₁
  have pa₂ : IsPer a₂ := pe.mul pU₂
  have pb₁ : IsPer b₁ := pe.mul pW₁
  have pb₂ : IsPer b₂ := pe.mul pW₂
  have hpt : ∀ q : Pt 3, q = ![q 0, q 1, q 2] := fun q => by ext i; fin_cases i <;> rfl
  have dU : SF.pd 1 U₁ + SF.pd 2 U₂ = 0 := by
    ext q
    rw [hpt q, coe_add, Pi.add_apply]
    have := hud (q 1, q 2)
    rw [divg] at this
    rw [← (hasDerivAt_pd1 U₁ _ _ _).deriv, ← (hasDerivAt_pd2 U₂ _ _ _).deriv]
    exact this
  have dW : SF.pd 1 W₁ + SF.pd 2 W₂ = 0 := by
    ext q
    rw [hpt q, coe_add, Pi.add_apply]
    have := hBd (q 1, q 2)
    rw [divg] at this
    rw [← (hasDerivAt_pd1 W₁ _ _ _).deriv, ← (hasDerivAt_pd2 W₂ _ _ _).deriv]
    exact this
  have da : SF.pd 1 a₁ + SF.pd 2 a₂ = 0 := by
    rw [ha₁, ha₂, pd_mul, pd_mul, e1, e2]; linear_combination e * dU
  have db : SF.pd 1 b₁ + SF.pd 2 b₂ = 0 := by
    rw [hb₁, hb₂, pd_mul, pd_mul, e1, e2]; linear_combination e * dW
  -- the residuals and the pressure of the switched data
  set R₁ := resD a₁ a₂ b₁ b₂ a₁ b₁ with hR₁
  set R₂ := resD a₁ a₂ b₁ b₂ a₂ b₂ with hR₂
  set Q₁ := resD a₁ a₂ b₁ b₂ b₁ a₁ with hQ₁
  set Q₂ := resD a₁ a₂ b₁ b₂ b₂ a₂ with hQ₂
  have pR₁ : IsPer R₁ := isPer_resD pa₁ pa₂ pb₁ pb₂ pa₁ pb₁
  have pR₂ : IsPer R₂ := isPer_resD pa₁ pa₂ pb₁ pb₂ pa₂ pb₂
  have pQ₁ : IsPer Q₁ := isPer_resD pa₁ pa₂ pb₁ pb₂ pb₁ pa₁
  have pQ₂ : IsPer Q₂ := isPer_resD pa₁ pa₂ pb₁ pb₂ pb₂ pa₂
  obtain ⟨q, pq, hq⟩ := exists_poisson (SF.pd 1 R₁ + SF.pd 2 R₂) ((pR₁.pd 1).add (pR₂.pd 2))
  have hq' : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x y : ℝ,
      lap q ![t, x, y] = (SF.pd 1 R₁ + SF.pd 2 R₂) ![t, x, y] := by
    intro t ht x y
    rw [hq t ht, cellInt_add, cellInt_pd1 pR₁, cellInt_pd2 pR₂]; ring
  set F₁ := R₁ - SF.pd 1 q with hF₁
  set F₂ := R₂ - SF.pd 2 q with hF₂
  have pF₁ : IsPer F₁ := pR₁.sub (pq.pd 1)
  have pF₂ : IsPer F₂ := pR₂.sub (pq.pd 2)
  -- the switched data vanish after the time `1/4`
  have hzero : ∀ s : ℝ, 1 / 4 ≤ s → ∀ x : ℝ × ℝ, vec a₁ a₂ s x = 0 ∧ vec b₁ b₂ s x = 0 := by
    intro s hs x
    have : e ![s, x.1, x.2] = 0 := etaS_eq_zero hs
    constructor <;>
    · refine Prod.ext ?_ ?_ <;> simp [vec, ha₁, ha₂, hb₁, hb₂, this]
  -- auxiliary facts
  have one_le : (1 : ℕ∞ω) ≤ ∞ := by simp
  have cv : ∀ (a b : SF3 ℝ) (t : ℝ), ContDiff ℝ 1 (vec a b t) := fun a b t =>
    ((contDiff_vec a b).comp (contDiff_const.prodMk contDiff_id)).of_le one_le
  have cs : ∀ (a : SF3 ℝ) (t : ℝ), ContDiff ℝ 1 (scal a t) := fun a t =>
    ((contDiff_scal a).comp (contDiff_const.prodMk contDiff_id)).of_le one_le
  have hIcc : ∀ t ∈ Icc 0 T, t ∈ Icc (0 : ℝ) 2 := fun t ht => ⟨ht.1, ht.2.trans T2⟩
  have sf1 : SmoothOn 1 (Icc 0 T) f := ⟨sf.1.of_le one_le, sf.2⟩
  have sg1 : SmoothOn 1 (Icc 0 T) g := ⟨sg.1.of_le one_le, sg.2⟩
  have su1 := su.add (smoothOn_vec (n := ⊤) (Ico 0 T) pa₁ pa₂)
  have sB1 := sB.add (smoothOn_vec (n := ⊤) (Ico 0 T) pb₁ pb₂)
  have hvu : ∀ t, vec a₁ a₂ t = etaS t • u₀ := fun t => by
    funext x; exact Prod.ext rfl rfl
  have hvB : ∀ t, vec b₁ b₂ t = etaS t • B₀ := fun t => by
    funext x; exact Prod.ext rfl rfl
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  -- the mean of the residuals
  have mean0 : ∀ (U : SF3 ℝ), SF.pd 0 U = 0 → ∀ t, cellInt U t = 0 → cellInt (SF.pd 0 (e * U)) t = 0 := by
    intro U hU t ht
    have : SF.pd 0 (e * U) = lift 0 (d1 etaS) * U := by
      rw [pd_mul, hU, he, pd_lift_self]; ring
    rw [this, cellInt_lift_mul, ht, mul_zero]
  -- derivatives in time
  have dtime : ∀ (v : ℝ → ℝ × ℝ → ℝ × ℝ) (a b : SF3 ℝ), SmoothOn ∞ (Ico 0 T) v → ∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (fun s => v s x + vec a b s x) (Ico 0 T) t =
        derivWithin (fun s => v s x) (Ico 0 T) t + vec (SF.pd 0 a) (SF.pd 0 b) t x := by
    intro v a b hv t ht x
    have h1 : ContDiffOn ℝ ∞ (fun s => v s x) (Ico 0 T) :=
      hv.1.comp (f := fun s : ℝ => (s, x)) (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs => ⟨hs, mem_univ _⟩
    exact ((((h1.differentiableOn (by simp)) t ht).hasDerivWithinAt).add
      (hasDerivAt_vec a b t x).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ico 0 T t ht)
  have late : ∀ t, 1 / 2 ≤ t → ∀ x : ℝ × ℝ, vec (SF.pd 0 a₁) (SF.pd 0 a₂) t x = 0 ∧
      vec (SF.pd 0 b₁) (SF.pd 0 b₂) t x = 0 := by
    intro t ht x
    have hev : ∀ᶠ s in 𝓝 t, 1 / 4 ≤ s := by
      filter_upwards [Ioi_mem_nhds (show (1 / 4 : ℝ) < t by linarith)] with s hs using le_of_lt hs
    constructor
    · refine (hasDerivAt_vec a₁ a₂ t x).unique ((hasDerivAt_const t (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hev] with s hs using (hzero s hs x).1
    · refine (hasDerivAt_vec b₁ b₂ t x).unique ((hasDerivAt_const t (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hev] with s hs using (hzero s hs x).2
  have adv0 : ∀ v : ℝ × ℝ → ℝ × ℝ, ∀ x, adv 0 v x = 0 := fun v x => by simp [adv]
  have hgrad : ∀ t ∈ Ico 0 T, ∀ x, grad (fun y => p t y - scal q t y) x =
      grad (p t) x - vec (SF.pd 1 q) (SF.pd 2 q) t x := by
    intro t ht x
    have h1 := pd₁_sub (hsol.p_C1 t ht).1 (cs q t) x
    have h2 := pd₂_sub (hsol.p_C1 t ht).1 (cs q t) x
    rw [pd₁_scal] at h1
    rw [pd₂_scal] at h2
    exact Prod.ext h1 h2
  have hearly' : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ v w : ℝ × ℝ → ℝ × ℝ,
      (fun x => u t x + v x) = v ∧ (fun x => B t x + w x) = w := by
    intro t ht v w
    obtain ⟨h1, h2⟩ := hearly t ht
    constructor
    · funext x; rw [h1]; simp
    · funext x; rw [h2]; simp
  have hlate' : ∀ t, 1 / 2 ≤ t → (fun x => u t x + vec a₁ a₂ t x) = u t ∧
      (fun x => B t x + vec b₁ b₂ t x) = B t := by
    intro t ht
    constructor
    · funext x; rw [(hzero t (by linarith) x).1, add_zero]
    · funext x; rw [(hzero t (by linarith) x).2, add_zero]
  refine ⟨T, fun t x => f t x + vec F₁ F₂ t x, fun t x => g t x + vec Q₁ Q₂ t x,
    fun t x => u t x + vec a₁ a₂ t x, fun t x => B t x + vec b₁ b₂ t x,
    fun t x => p t x - scal q t x, by linarith, T2, sf.add (smoothOn_vec _ pF₁ pF₂),
    sg.add (smoothOn_vec _ pQ₁ pQ₂), ?_, ?_, ?_, ?_, ?_, ?_, su1, sB1, sp.sub (smoothOn_scal _ pq),
    ?_, ?_, ?_⟩
  · -- the forces are divergence free
    intro t ht
    constructor
    · intro x
      rw [divg_add (sf1.contDiff_slice ht) (cv F₁ F₂ t), (hdiv t ht).1 x, divg_vec, zero_add]
      have h1 := hq' t (hIcc t ht) x.1 x.2
      have h2 : SF.pd 1 F₁ + SF.pd 2 F₂ = SF.pd 1 R₁ + SF.pd 2 R₂ - lap q := by
        rw [hF₁, hF₂, map_sub, map_sub, lap]; ring
      have h3 := congrArg (fun G : SF3 ℝ => G ![t, x.1, x.2]) h2
      simp only [coe_add, coe_sub, Pi.add_apply, Pi.sub_apply] at h3 h1
      rw [h3, h1, sub_self]
    · intro x
      rw [divg_add (sg1.contDiff_slice ht) (cv Q₁ Q₂ t), (hdiv t ht).2 x, divg_vec, zero_add]
      exact congrArg (fun G : SF3 ℝ => G ![t, x.1, x.2]) (div_resD_induction da db)
  · -- the mean of the first force
    intro hm t ht
    refine zeroMean_add (sf1.contDiff_slice ht).continuous (cv F₁ F₂ t).continuous (hmean t ht).1 ?_
    refine zeroMean_vec ?_ ?_
    · rw [hF₁, cellInt_sub, cellInt_pd1 pq, hR₁, cellInt_resD da db pa₁ pa₂ pb₁ pb₂ pa₁ pb₁,
        mean0 U₁ (pd0_ofX _ _) t hm.1, sub_zero]
    · rw [hF₂, cellInt_sub, cellInt_pd2 pq, hR₂, cellInt_resD da db pa₁ pa₂ pb₁ pb₂ pa₂ pb₂,
        mean0 U₂ (pd0_ofX _ _) t hm.2, sub_zero]
  · -- the mean of the second force
    intro hm t ht
    refine zeroMean_add (sg1.contDiff_slice ht).continuous (cv Q₁ Q₂ t).continuous (hmean t ht).2 ?_
    refine zeroMean_vec ?_ ?_
    · rw [hQ₁, cellInt_resD da db pa₁ pa₂ pb₁ pb₂ pb₁ pa₁, mean0 W₁ (pd0_ofX _ _) t hm.1]
    · rw [hQ₂, cellInt_resD da db pa₁ pa₂ pb₁ pb₂ pb₂ pa₂, mean0 W₂ (pd0_ofX _ _) t hm.2]
  · -- the equations
    refine ⟨⟨su1.1.of_le one_le, su1.2⟩, ⟨sB1.1.of_le one_le, sB1.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact ⟨(hsol.p_C1 t ht).1.sub (cs q t), (sp.sub (smoothOn_scal (n := ⊤) (Ico 0 T) pq)).2 t ht⟩
    · intro t ht x
      rw [divg_add (hsol.u_C1.contDiff_slice ht) (cv a₁ a₂ t), hsol.div_u t ht x, divg_vec, zero_add]
      exact congrArg (fun G : SF3 ℝ => G ![t, x.1, x.2]) da
    · intro t ht x
      rw [divg_add (hsol.B_C1.contDiff_slice ht) (cv b₁ b₂ t), hsol.div_B t ht x, divg_vec, zero_add]
      exact congrArg (fun G : SF3 ℝ => G ![t, x.1, x.2]) db
    · intro t ht x
      have hm := hsol.momentum t ht x
      rw [dtime u a₁ a₂ su t ht x, hgrad t ht x]
      rcases lt_or_ge t (1 / 2) with h | h
      · have hte : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1, h⟩
        rw [(hearly t hte).1, (hearly t hte).2, adv0] at hm
        rw [(hearly' t hte _ (vec b₁ b₂ t)).1, (hearly' t hte (vec a₁ a₂ t) _).2, adv_vec, adv_vec]
        have h1 := congrArg Prod.fst hm
        have h2 := congrArg Prod.snd hm
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
        refine Prod.ext ?_ ?_
        · simp only [vec, hF₁, hR₁, resD, Prod.fst_add, Prod.fst_sub, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          linarith
        · simp only [vec, hF₂, hR₂, resD, Prod.snd_add, Prod.snd_sub, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          linarith
      · rw [(hlate' t h).1, (hlate' t h).2, (late t h x).1]
        have z1 := congrArg Prod.fst (hzero t (by linarith) x).1
        have z2 := congrArg Prod.snd (hzero t (by linarith) x).1
        have z3 := congrArg Prod.fst (hzero t (by linarith) x).2
        have z4 := congrArg Prod.snd (hzero t (by linarith) x).2
        have z5 := congrArg Prod.fst (late t h x).1
        have z6 := congrArg Prod.snd (late t h x).1
        simp only [vec, Prod.fst_zero, Prod.snd_zero] at z1 z2 z3 z4 z5 z6
        have h1 := congrArg Prod.fst hm
        have h2 := congrArg Prod.snd hm
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        refine Prod.ext ?_ ?_
        · simp only [vec, hF₁, hR₁, resD, Prod.fst_add, Prod.fst_sub, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply, z1, z2, z3, z4, z5, Prod.fst_zero]
          linarith
        · simp only [vec, hF₂, hR₂, resD, Prod.snd_add, Prod.snd_sub, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply, z1, z2, z3, z4, z6, Prod.snd_zero]
          linarith
    · intro t ht x
      have hm := hsol.induction t ht x
      rw [dtime B b₁ b₂ sB t ht x]
      rcases lt_or_ge t (1 / 2) with h | h
      · have hte : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1, h⟩
        rw [(hearly t hte).1, (hearly t hte).2, adv0] at hm
        rw [(hearly' t hte _ (vec b₁ b₂ t)).1, (hearly' t hte (vec a₁ a₂ t) _).2, adv_vec, adv_vec]
        have h1 := congrArg Prod.fst hm
        have h2 := congrArg Prod.snd hm
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
        refine Prod.ext ?_ ?_
        · simp only [vec, hQ₁, resD, Prod.fst_add, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          linarith
        · simp only [vec, hQ₂, resD, Prod.snd_add, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          linarith
      · rw [(hlate' t h).1, (hlate' t h).2, (late t h x).2]
        have z1 := congrArg Prod.fst (hzero t (by linarith) x).1
        have z2 := congrArg Prod.snd (hzero t (by linarith) x).1
        have z3 := congrArg Prod.fst (hzero t (by linarith) x).2
        have z4 := congrArg Prod.snd (hzero t (by linarith) x).2
        have z5 := congrArg Prod.fst (late t h x).2
        have z6 := congrArg Prod.snd (late t h x).2
        simp only [vec, Prod.fst_zero, Prod.snd_zero] at z1 z2 z3 z4 z5 z6
        have h1 := congrArg Prod.fst hm
        have h2 := congrArg Prod.snd hm
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        refine Prod.ext ?_ ?_
        · simp only [vec, hQ₁, resD, Prod.fst_add, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply, z1, z2, z3, z4, z5, Prod.fst_zero]
          linarith
        · simp only [vec, hQ₂, resD, Prod.snd_add, coe_add, coe_sub, coe_mul,
            Pi.add_apply, Pi.sub_apply, Pi.mul_apply, z1, z2, z3, z4, z6, Prod.snd_zero]
          linarith
  · -- the initial data
    funext x
    change u 0 x + vec a₁ a₂ 0 x = u₀ x
    rw [(hearly 0 h0).1, hvu, etaS_zero]; simp
  · funext x
    change B 0 x + vec b₁ b₂ 0 x = B₀ x
    rw [(hearly 0 h0).2, hvB, etaS_zero]; simp
  · refine blu.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < T by linarith)] with t ht
    rw [(hlate' t ht.1.le).1]
  · refine blB.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < T by linarith)] with t ht
    rw [(hlate' t ht.1.le).2]
  · intro α hα
    obtain ⟨C, hC⟩ := hol α hα
    obtain ⟨C1, hC1, h1⟩ := exists_holderBound_of_periodic (hu.of_le one_le) hup hα
    obtain ⟨C2, hC2, h2⟩ := exists_holderBound_of_periodic (hB.of_le one_le) hBp hα
    refine ⟨C + (C1 + C2), fun t ht => ?_⟩
    have hη : |etaS t| ≤ 1 := by
      rw [abs_of_nonneg (etaS_mem t).1]; exact (etaS_mem t).2
    constructor
    · have := (hC t ht).1.add ((h1.smul hη).mono (by linarith : C1 ≤ C1 + C2))
      rw [← hvu] at this; exact this
    · have := (hC t ht).2.add ((h2.smul hη).mono (by linarith : C2 ≤ C1 + C2))
      rw [← hvB] at this; exact this

end MHD
