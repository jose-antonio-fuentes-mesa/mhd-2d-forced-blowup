/-
Proposition 6.6 of the paper: the first stage.
-/
import Mhd.Shear.Profile

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-! ### Operations on the classes `𝒳` and `𝒴` -/

section XY

variable {a b : ℤ} {A Z A' Z' : Fam k 4 ℂ}

theorem nav_add' {C : Config k} (F K : Prof) : C.nav (F + K) = C.nav F + C.nav K := Config.nav_add F K

theorem InX.up (h : InX a A Z) (hab : a ≤ b) : InX b A Z :=
  ⟨h.perA, h.perZ, h.supA, h.supZ, h.clA.up hab, h.clZ.up hab, h.clM.up (by linarith)⟩

theorem InX.add (h : InX a A Z) (h' : InX a A' Z') : InX a (fun C => A C + A' C) (fun C => Z C + Z' C) :=
  ⟨fun C => (h.perA C).add (h'.perA C), fun C => (h.perZ C).add (h'.perZ C),
    fun C => (h.supA C).add (h'.supA C), fun C => (h.supZ C).add (h'.supZ C), h.clA.add h'.clA,
    h.clZ.add h'.clZ, (h.clM.add h'.clM).congr' fun _ => (nav_add' _ _).symm⟩

theorem InY.up (h : InY a A Z) (hab : a ≤ b) : InY b A Z :=
  ⟨h.perA, h.perZ, h.supA, h.supZ, h.clA.up hab, h.clZ.up hab, h.clM.up (by linarith)⟩

theorem InY.add (h : InY a A Z) (h' : InY a A' Z') : InY a (fun C => A C + A' C) (fun C => Z C + Z' C) :=
  ⟨fun C => (h.perA C).add (h'.perA C), fun C => (h.perZ C).add (h'.perZ C),
    fun C => (h.supA C).add (h'.supA C), fun C => (h.supZ C).add (h'.supZ C), h.clA.add h'.clA,
    h.clZ.add h'.clZ, (h.clM.add h'.clM).congr' fun _ => (nav_add' _ _).symm⟩

theorem nav_const_mul {C : Config k} (c : ℂ) (F : Prof) : C.nav (const c * F) = const c * C.nav F := by
  rw [Config.nav, Config.av_const_mul, Config.nav]; ring

theorem InY.smul (h : InY a A Z) (c : ℂ) : InY a (fun C => const c * A C) (fun C => const c * Z C) :=
  ⟨fun C => (Slow.const _).perT.mul (h.perA C), fun C => (Slow.const _).perT.mul (h.perZ C),
    fun C => (h.supA C).mul_left _, fun C => (h.supZ C).mul_left _,
    (isO_numeral c).coef_mul h.clA (by linarith), (isO_numeral c).coef_mul h.clZ (by linarith),
    ((isO_numeral c).coef_mul h.clM (by linarith)).congr' fun C => (nav_const_mul _ _).symm⟩

theorem InY.congr (h : InY a A Z) (hA : ∀ C, A C = A' C) (hZ : ∀ C, Z C = Z' C) : InY a A' Z' := by
  rw [← funext hA, ← funext hZ]; exact h

theorem InY.zero : InY a (fun _ => 0) (fun _ => 0 : Fam k 4 ℂ) := by
  have h : ∀ b, IsO (fr4 J1 1) (fun _ => (0 : Prof)) (Wt b (wpw (k := k))) := fun b =>
    isO_zero_wt (Eventually.of_forall fun C _ _ => (mul_pos (C.pf_pos _) (C.wf_pos _)).le)
  exact ⟨fun _ => PerT.zero, fun _ => PerT.zero, fun _ => SupZ.zero, fun _ => SupZ.zero, h _, h _,
    (h _).congr' fun C => by rw [Config.nav, Config.av_zero, mul_zero]⟩

/-- The quadratic terms of one pair. -/
theorem InX.gainQ_self (h : InX a A Z) : InY (a + a - 1) (fun C => C.QA (Z C) (A C))
    (fun C => C.QZ (A C) (Z C) (A C) (Z C)) := by
  have hhalf : (const (1 / 2) * 2 : Prof) = 1 := by
    have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [e, ← map_mul, ← map_one const]; norm_num
  exact ((h.gainQ h).smul (1 / 2)).congr (fun C => by linear_combination C.QA (Z C) (A C) * hhalf)
    fun C => by linear_combination C.QZ (A C) (Z C) (A C) (Z C) * hhalf

end XY

namespace Config

variable {C : Config k}

theorem PA_add (A Z A' Z' : Prof) : C.PA (A + A') (Z + Z') = C.PA A Z + C.PA A' Z' := by
  simp only [PA, map_add, NS_add, In_add]; ring

theorem PZ_add (A Z A' Z' : Prof) : C.PZ (A + A') (Z + Z') = C.PZ A Z + C.PZ A' Z' := by
  simp only [PZ, map_add, lp_add]; ring

theorem QA_add {A Z A' Z' : Prof} (hZ : SupZ 1 Z) (hZ' : SupZ 1 Z') :
    C.QA (Z + Z') (A + A') = C.QA Z A + (C.QA Z A' + C.QA Z' A) + C.QA Z' A' := by
  simp only [QA, Bo_add hZ hZ', brk_add_left, brk_add_right]; ring

theorem QZ_add {A Z A' Z' : Prof} (hZ : SupZ 1 Z) (hZ' : SupZ 1 Z') :
    C.QZ (A + A') (Z + Z') (A + A') (Z + Z') =
      C.QZ A Z A Z + (C.QZ A Z A' Z' + C.QZ A' Z' A Z) + C.QZ A' Z' A' Z' := by
  simp only [QZ, Bo_add hZ hZ', brk_add_left, brk_add_right, lp_add]; ring

/-! ### Symmetries of the residuals -/

theorem tr_neg (F : Prof) : C.tr (-F) = -C.tr F := map_neg _ _

theorem RA_conj {σ : SF ℝ ℝ} {A Z : Prof} (hA : SF.conj A = A) (hZ : SF.conj Z = Z) (hs : SupZ 1 Z) :
    SF.conj (C.RA σ A Z) = C.RA σ A Z := by
  have h1 := Bo_conj (C := C) hs
  have h2 := NS_conj (C := C) Z
  rw [hZ] at h1 h2
  have h3 := tr_conj (C := C) A
  have h4 := brk_conj (C := C) (C.Bo Z) A
  have h5 := dd_conj (C := C) 0 (C.NS Z)
  rw [hA] at h3
  rw [← h1, hA] at h4
  rw [← h2] at h5
  rw [RA, map_sub, map_add, map_mul, map_mul, conj_const, Complex.conj_ofReal, conj_ofReal, ← h3, ← h4,
    ← h5]

theorem RZ_conj {σ : SF ℝ ℝ} {A Z : Prof} (hA : SF.conj A = A) (hZ : SF.conj Z = Z) (hs : SupZ 1 Z) :
    SF.conj (C.RZ σ A Z) = C.RZ σ A Z := by
  have h1 := Bo_conj (C := C) hs
  rw [hZ] at h1
  have h2 := lp_conj (C := C) A
  rw [hA] at h2
  have h3 := tr_conj (C := C) Z
  rw [hZ] at h3
  have h4 := brk_conj (C := C) (C.Bo Z) Z
  rw [← h1, hZ] at h4
  have h5 := brk_conj (C := C) A (C.lp A)
  rw [← h2, hA] at h5
  have h6 := dd_conj (C := C) 0 (C.lp A)
  rw [← h2] at h6
  rw [RZ, map_sub, map_add, map_mul, map_mul, map_sub, conj_const, Complex.conj_ofReal, conj_ofReal,
    ← h3, ← h4, ← h5, ← h6]

theorem RA_rfl4 {σ : SF ℝ ℝ} {A Z : Prof} (hA : rfl4 A = -A) (hZ : rfl4 Z = Z) (hs : SupZ 1 Z)
    (hp : PerT C.P Z) : rfl4 (C.RA σ A Z) = -C.RA σ A Z := by
  have h1 := Bo_rfl4 (C := C) hp hs
  have h2 := NS_rfl4 (C := C) hp
  rw [hZ] at h1 h2
  have h3 := tr_rfl4 (C := C) A
  rw [hA, tr_neg] at h3
  have h4 := brk_rfl4 (C := C) (C.Bo Z) A
  rw [← h1, hA] at h4
  have h5 := dd_rfl4 (C := C) 0 (C.NS Z)
  rw [← h2] at h5
  have e1 : rfl4 (C.dd 0 (C.NS Z)) = -C.dd 0 (C.NS Z) := neg_eq_iff_eq_neg.1 h5.symm
  have ec : rfl4 (const ((C.Γ : ℝ) : ℂ) : Prof) = const ((C.Γ : ℝ) : ℂ) := rfl
  have es : rfl4 (sgp σ) = sgp σ := rfl
  have e2 : C.brk (C.Bo Z) (-A) = -C.brk (C.Bo Z) A := by simp only [brk_eq, map_neg]; ring
  rw [RA, map_sub, map_add, map_mul, map_mul, ec, es, ← h3, ← h4, e1, e2]; ring

theorem RZ_rfl4 {σ : SF ℝ ℝ} {A Z : Prof} (hA : rfl4 A = -A) (hZ : rfl4 Z = Z) (hs : SupZ 1 Z)
    (hp : PerT C.P Z) : rfl4 (C.RZ σ A Z) = C.RZ σ A Z := by
  have h1 := Bo_rfl4 (C := C) hp hs
  rw [hZ] at h1
  have h2 := lp_rfl4 (C := C) A
  rw [hA, lp_neg] at h2
  have h3 := tr_rfl4 (C := C) Z
  rw [hZ] at h3
  have h4 := brk_rfl4 (C := C) (C.Bo Z) Z
  rw [← h1, hZ] at h4
  have h5 := brk_rfl4 (C := C) A (C.lp A)
  rw [← h2, hA] at h5
  have h6 := dd_rfl4 (C := C) 0 (C.lp A)
  rw [← h2, map_neg] at h6
  have e1 : rfl4 (C.dd 0 (C.lp A)) = C.dd 0 (C.lp A) := (neg_injective h6).symm
  have ec : rfl4 (const ((C.Γ : ℝ) : ℂ) : Prof) = const ((C.Γ : ℝ) : ℂ) := rfl
  have es : rfl4 (sgp σ) = sgp σ := rfl
  have e2 : C.brk (-A) (-C.lp A) = C.brk A (C.lp A) := by simp only [brk_eq, map_neg]; ring
  rw [RZ, map_sub, map_add, map_mul, map_mul, map_sub, ec, es, ← h3, ← h4, ← h5, e1, e2]

/-! ### After the last pulse -/

theorem sig_last {t : ℝ} (ht : C.tB < t) : C.sigma t = 0 ∧ C.sigP t = 0 ∧ C.sigM t = 0 := by
  have h0 : ∀ j ∈ C.ixs, d1 (C.sj j) t = 0 := by
    intro j hj
    refine itd_d1_sj_zero (n := 0) fun hs => ?_
    have h2 := C.τ_mono (C.mem_ixs.1 hj).2 le_rfl
    have : C.tB = C.τ (2 * C.N) := rfl
    linarith [hs.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [sigma, SF.sum_apply]; exact Finset.sum_eq_zero h0
  · rw [sigP, SF.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    change C.kj j * d1 (C.sj j) t = 0
    rw [h0 j hj, mul_zero]
  · rw [sigM, SF.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    change (C.kj j)⁻¹ * d1 (C.sj j) t = 0
    rw [h0 j hj, mul_zero]

/-- All the terms of `𝖯_A + 𝖰_A` contain a derivative of `A` in `z` or `θ`. -/
theorem PQA_zero {A Z : Prof} {t x y θ : ℝ} (ht : C.tB < t)
    (h : ∀ i : Fin 4, i ≠ 0 → pd i A ![t, x, y, θ] = 0) :
    C.PA A Z ![t, x, y, θ] = 0 ∧ C.QA Z A ![t, x, y, θ] = 0 := by
  obtain ⟨s1, _, s3⟩ := sig_last ht
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have ed : ∀ c, C.dd c A ![t, x, y, θ] = 0 := by
    intro c
    rw [dd_eq]
    change _ * pd 3 A _ + _ * pd (zi c) A _ = 0
    rw [e3, h _ (zi_ne_zero c)]; ring
  constructor
  · have : C.PA A Z = rc (C.vh 0) * pd 1 A + rc (C.vh 1) * pd 2 A + rc (const C.ν * C.ee 0) * pd 3 A -
        (sgp C.sigma * C.dd 0 (C.NS Z) - rc (lift 0 C.sigM) * C.In Z) := by rw [PA, tr_eq]; ring
    rw [this]
    change _ * pd 1 A _ + _ * pd 2 A _ + _ * pd 3 A _ - (((C.sigma t : ℝ) : ℂ) * _ -
      ((C.sigM t : ℝ) : ℂ) * _) = 0
    rw [e1, e2, e3, s1, s3]; simp
  · rw [QA, brk_eq]
    change _ * (_ * C.dd 1 A _ - _ * C.dd 0 A _) = 0
    rw [ed, ed]; ring

/-- All the terms of `𝖯_Z + 𝖰_Z` contain a derivative of `A` or `Z` in `z` or `θ`. -/
theorem PQZ_zero {A Z : Prof} {t x y θ : ℝ} (ht : C.tB < t)
    (h : ∀ i : Fin 4, i ≠ 0 → pd i A ![t, x, y, θ] = 0) (h' : ∀ i : Fin 4, i ≠ 0 → pd i Z ![t, x, y, θ] = 0) :
    C.PZ A Z ![t, x, y, θ] = 0 ∧ C.QZ A Z A Z ![t, x, y, θ] = 0 := by
  obtain ⟨s1, s2, _⟩ := sig_last ht
  have e1 := h' 1 (by decide)
  have e2 := h' 2 (by decide)
  have e3 := h' 3 (by decide)
  have ed : ∀ (F : Prof), (∀ i : Fin 4, i ≠ 0 → pd i F ![t, x, y, θ] = 0) →
      ∀ c, C.dd c F ![t, x, y, θ] = 0 := by
    intro F h c
    rw [dd_eq]
    change _ * pd 3 F _ + _ * pd (zi c) F _ = 0
    rw [h 3 (by decide), h _ (zi_ne_zero c)]; ring
  constructor
  · have : C.PZ A Z = rc (C.vh 0) * pd 1 Z + rc (C.vh 1) * pd 2 Z + rc (const C.ν * C.ee 0) * pd 3 Z -
        (sgp C.sigma * C.dd 0 (C.lp A) - rc (lift 0 C.sigP) * pd 3 (pd 3 (pd 3 A))) := by
      rw [PZ, tr_eq]; ring
    rw [this]
    change _ * pd 1 Z _ + _ * pd 2 Z _ + _ * pd 3 Z _ - (((C.sigma t : ℝ) : ℂ) * _ -
      ((C.sigP t : ℝ) : ℂ) * _) = 0
    rw [e1, e2, e3, s1, s2]; simp
  · rw [QZ, brk_eq, brk_eq]
    change _ * ((_ * C.dd 1 Z _ - _ * C.dd 0 Z _) - (C.dd 0 A _ * _ - C.dd 1 A _ * _)) = 0
    rw [ed Z h', ed Z h', ed A h, ed A h]; ring

end Config

/-- A function whose derivative in time vanishes after `t₀` keeps its values. -/
theorem const_after {F : Prof} {t₀ t x y θ : ℝ} (ht : t₀ ≤ t)
    (h : ∀ s ∈ Ioc t₀ t, pd 0 F ![s, x, y, θ] = 0) : F ![t, x, y, θ] = F ![t₀, x, y, θ] := by
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
    (f := fun s => F ![s, x, y, θ]) (f' := fun s => pd 0 F ![s, x, y, θ])
    (fun s _ => hasDerivAt_e0 _ x y θ s)
    ((continuous_iff_continuousAt.2 fun s => (hasDerivAt_e0 (pd 0 F) x y θ s).continuousAt).intervalIntegrable _ _)
  have h3 : ∫ s in t₀..t, pd 0 F ![s, x, y, θ] = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => h s (by rwa [uIoc_of_le ht] at hs))
  rw [h3] at h2
  exact (sub_eq_zero.1 h2.symm)

/-- Functions which are constant near a point of a slice `t = const` have zero derivatives in `z, θ`. -/
theorem pd_zero_of_slice {F : Prof} {t x y θ : ℝ} {c : ℂ} {U : Set (Pt 4)} (hU : IsOpen U)
    (hp : (![t, x, y, θ] : Pt 4) ∈ U)
    (h : ∀ x' y' θ' : ℝ, (![t, x', y', θ'] : Pt 4) ∈ U → F ![t, x', y', θ'] = c) (i : Fin 4) (hi : i ≠ 0) :
    pd i F ![t, x, y, θ] = 0 := by
  have hc : Continuous fun q : Pt 4 => (![t, q 1, q 2, q 3] : Pt 4) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_apply 3
  have h1 : ⇑(frz t F) =ᶠ[𝓝 ![t, x, y, θ]] ⇑(const c : Prof) := by
    filter_upwards [(hU.preimage hc).mem_nhds hp] with q hq
    obtain ⟨t', x', y', θ', rfl⟩ := pt4_cases q
    rw [frz_vec]; exact h x' y' θ' hq
  have h2 := (D_congr_of_eventuallyEq h1 (Pi.single i 1)).eq_of_nhds
  change pd i (frz t F) _ = pd i (const c) _ at h2
  rw [pd_frz_ne _ _ hi, frz_vec, pd_const] at h2
  exact h2

/-! ### The first stage -/

/-- The target `χ₁ χ_c φ⁰`. -/
def tphi (C : Config k) : Prof := rc (chi1 * lift 3 (phi0 * chic C.L))

/-- The region of property (iii): the core. -/
def InCore (C : Config k) (t x y θ : ℝ) : Prop :=
  C.tB ≤ t ∧ |x| < 1 / 2 ∧ |y| < 1 / 2 ∧ |θ| < C.L - 1

/-- The conclusions of Proposition 6.6. -/
structure Stage1 (n : ℕ) (A0 A Z : Fam k 4 ℂ) : Prop where
  inX : InX 0 A Z
  sym : SymX A Z
  /-- (i) -/
  res : InY (-(n : ℤ) - 1) (fun C => C.RA C.sigma (A C) (Z C)) (fun C => C.RZ C.sigma (A C) (Z C))
  /-- (ii) -/
  tarA : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → A C ![C.tB, x, y, θ] = 0
  tarI : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → C.In (Z C) ![C.tB, x, y, θ] =
    ((chi1 ![C.tB, x, y, θ] * U0 θ : ℝ) : ℂ) - θ * C.av (Z C) ![C.tB, x, y, θ]
  tarZ : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → Z C ![C.tB, x, y, θ] =
    ((chi1 ![C.tB, x, y, θ] * W0 θ : ℝ) : ℂ)
  /-- (iii) -/
  core : ∀ C : Config k, ∀ t x y θ : ℝ, InCore C t x y θ → A C ![t, x, y, θ] = 0 ∧
    (|θ| < 2 → Z C ![t, x, y, θ] = 1) ∧ (3 < |θ| → Z C ![t, x, y, θ] = 0)
  /-- (iv) -/
  near : IsO (fr4 J1 1) (fun C => A C - A0 C) (Wt (-1) ww)

/-- The property (iii) for the next approximation. -/
theorem core_step {C : Config k} {A Z A' Z' : Prof}
    (hAt : ∀ x y θ : ℝ, |θ| < C.L - 1 → A' ![C.tB, x, y, θ] = 0)
    (hZt : ∀ x y θ : ℝ, |θ| < C.L - 1 → Z' ![C.tB, x, y, θ] = ((chi1 ![C.tB, x, y, θ] * W0 θ : ℝ) : ℂ))
    (hA : ∀ t x y θ : ℝ, InCore C t x y θ → C.tB < t → pd 0 A' ![t, x, y, θ] =
      -(C.PA A Z ![t, x, y, θ] + C.QA Z A ![t, x, y, θ]))
    (hZ : ∀ t x y θ : ℝ, InCore C t x y θ → C.tB < t → pd 0 Z' ![t, x, y, θ] =
      -(C.PZ A Z ![t, x, y, θ] + C.QZ A Z A Z ![t, x, y, θ]))
    (h : ∀ t x y θ : ℝ, InCore C t x y θ → A ![t, x, y, θ] = 0 ∧
      (|θ| < 2 → Z ![t, x, y, θ] = 1) ∧ (3 < |θ| → Z ![t, x, y, θ] = 0)) :
    ∀ t x y θ : ℝ, InCore C t x y θ → A' ![t, x, y, θ] = 0 ∧
      (|θ| < 2 → Z' ![t, x, y, θ] = 1) ∧ (3 < |θ| → Z' ![t, x, y, θ] = 0) := by
  have o1 : IsOpen {p : Pt 4 | |p 1| < 1 / 2 ∧ |p 2| < 1 / 2 ∧ |p 3| < C.L - 1} :=
    (isOpen_lt (continuous_apply 1).abs continuous_const).inter
      ((isOpen_lt (continuous_apply 2).abs continuous_const).inter
        (isOpen_lt (continuous_apply 3).abs continuous_const))
  have o2 : IsOpen {p : Pt 4 | |p 3| < 2} := isOpen_lt (continuous_apply 3).abs continuous_const
  have o3 : IsOpen {p : Pt 4 | 3 < |p 3|} := isOpen_lt continuous_const (continuous_apply 3).abs
  have dA : ∀ t x y θ : ℝ, InCore C t x y θ → ∀ i : Fin 4, i ≠ 0 → pd i A ![t, x, y, θ] = 0 := by
    intro t x y θ hp i hi
    exact pd_zero_of_slice o1 hp.2 (fun x' y' θ' hq => (h t x' y' θ' ⟨hp.1, hq⟩).1) i hi
  have dZ : ∀ t x y θ : ℝ, InCore C t x y θ → (|θ| < 2 ∨ 3 < |θ|) → ∀ i : Fin 4, i ≠ 0 →
      pd i Z ![t, x, y, θ] = 0 := by
    intro t x y θ hp hθ i hi
    rcases hθ with hθ | hθ
    · refine pd_zero_of_slice (c := 1) (o1.inter o2)
        ⟨hp.2, hθ⟩ (fun x' y' θ' hq => (h t x' y' θ' ⟨hp.1, hq.1⟩).2.1 hq.2) i hi
    · refine pd_zero_of_slice (c := 0) (o1.inter o3)
        ⟨hp.2, hθ⟩ (fun x' y' θ' hq => (h t x' y' θ' ⟨hp.1, hq.1⟩).2.2 hq.2) i hi
  intro t x y θ hp
  have hs : ∀ s ∈ Ioc C.tB t, InCore C s x y θ := fun s hs => ⟨hs.1.le, hp.2⟩
  have hχ : chi1 ![C.tB, x, y, θ] = 1 := chi1_eq_one hp.2.1.le hp.2.2.1.le
  have hZc : (|θ| < 2 ∨ 3 < |θ|) → Z' ![t, x, y, θ] = ((W0 θ : ℝ) : ℂ) := by
    intro hθ
    rw [const_after hp.1 fun s hs' => ?_, hZt x y θ hp.2.2.2, hχ, one_mul]
    obtain ⟨e1, e2⟩ := Config.PQZ_zero (A := A) (Z := Z) hs'.1 (dA s x y θ (hs s hs'))
      (dZ s x y θ (hs s hs') hθ)
    rw [hZ s x y θ (hs s hs') hs'.1, e1, e2, add_zero, neg_zero]
  refine ⟨?_, fun hθ => ?_, fun hθ => ?_⟩
  · rw [const_after hp.1 fun s hs' => ?_, hAt x y θ hp.2.2.2]
    obtain ⟨e1, e2⟩ := Config.PQA_zero (A := A) (Z := Z) hs'.1 (dA s x y θ (hs s hs'))
    rw [hA s x y θ (hs s hs') hs'.1, e1, e2, add_zero, neg_zero]
  · rw [hZc (Or.inl hθ), W0_one hθ.le, Complex.ofReal_one]
  · rw [hZc (Or.inr hθ), W0_zero hθ.le, Complex.ofReal_zero]

/-- The derivatives of the target. -/
theorem tphi_values (C : Config k) {t x y θ : ℝ} (hθ : |θ| < C.L - 1) :
    tphi C ![t, x, y, θ] = ((chi1 ![t, x, y, θ] * phi0 θ : ℝ) : ℂ) ∧
      pd 3 (tphi C) ![t, x, y, θ] = ((chi1 ![t, x, y, θ] * U0 θ : ℝ) : ℂ) ∧
      pd 3 (pd 3 (tphi C)) ![t, x, y, θ] = ((chi1 ![t, x, y, θ] * W0 θ : ℝ) : ℂ) := by
  have e0 : ⇑(phi0 * chic C.L) =ᶠ[𝓝 θ] ⇑phi0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hθ] with u hu
    change phi0 u * chic C.L u = phi0 u
    rw [chic_one (le_of_lt hu), mul_one]
  have hs : pd 3 chi1 = 0 := slow_cutz _ _
  have hd : ∀ g : SF ℝ ℝ, pd 3 (rc (chi1 * lift 3 g)) = rc (chi1 * lift 3 (d1 g)) := fun g => by
    rw [pd_ofReal, pd_mul, hs, pd_lift_self, mul_zero, add_zero]
  have v : ∀ g : SF ℝ ℝ, rc (chi1 * lift 3 g) ![t, x, y, θ] = ((chi1 ![t, x, y, θ] * g θ : ℝ) : ℂ) :=
    fun g => rfl
  have h1 : d1 (phi0 * chic C.L) θ = U0 θ := by
    have := (itd_congr e0 1).eq_of_nhds
    rw [itd_succ', itd_succ', d1_phi0] at this
    exact this
  have h2 : d1 (d1 (phi0 * chic C.L)) θ = W0 θ := by
    have := (itd_congr e0 2).eq_of_nhds
    rw [itd_succ', itd_succ', itd_succ', itd_succ', d1_phi0, d1_U0] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [tphi, v, e0.eq_of_nhds]
  · rw [tphi, hd, v, h1]
  · rw [tphi, hd, hd, v, h2]

/-- **Proposition 6.6 (first stage).** -/
theorem exists_stage1 : ∃ A0 : Fam k 4 ℂ,
    (∀ C : Config k, ∀ t x y θ : ℝ, C.tB ≤ t → |θ| < C.L - 1 →
      A0 C ![t, x, y, θ + 2 * C.L] = ((chi1 ![t, x, y, θ] * phi0 θ : ℝ) : ℂ) ∧
      A0 C ![t, x, y, θ - 2 * C.L] = -((chi1 ![t, x, y, θ] * phi0 θ : ℝ) : ℂ)) ∧
    ∀ n : ℕ, ∃ A Z : Fam k 4 ℂ, Stage1 n A0 A Z := by
  -- the first approximation
  have hφO : IsO (fr4 J1 1) (fun C : Config k => tphi C) (Wt 0 one1) :=
    ((isO_chi1).coef_mul (isO_mul_chic (f := fun _ => phi0) phi0_bound) (by norm_num)).ofReal
  have hφ0 : ∀ C : Config k, pd 0 (tphi C) = 0 := fun C => by
    have h1 : pd 0 chi1 = 0 := by
      rw [chi1, cutz, pd_mul, pd_lift_ne (by decide), pd_lift_ne (by decide)]; ring
    rw [tphi, pd_ofReal, pd_mul, h1, pd_lift_ne (by decide)]; simp
  have hφz : ∀ C : Config k, SupZ 1 (tphi C) := fun C => (supZ_chi1.mul_right _).ofReal
  have hφc : ∀ C : Config k, SF.conj (tphi C) = tphi C := fun C => conj_ofReal _
  have hφr : ∀ C : Config k, rfl4 (tphi C) = tphi C := fun C => by
    rw [tphi, rfl4_ofReal, map_mul, chi1, rfl4_cutz]
    congr 2
    ext p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    rw [rfl4_vec]
    change phi0 (-θ) * chic C.L (-θ) = phi0 θ * chic C.L θ
    rw [phi0_neg, chic_neg]
  have hsym0 : SymX (fun _ => 0) (fun _ => 0 : Fam k 4 ℂ) :=
    ⟨fun _ => map_zero _, fun _ => map_zero _, fun _ => by rw [map_zero, neg_zero], fun _ => map_zero _⟩
  obtain ⟨A0, Z0, h0, s0⟩ := exists_solver_sym (InY.zero (a := 0)) hsym0 hφO hφ0 hφz hφc hφr
  refine ⟨A0, fun C t x y θ ht hθ => ?_, fun n => ?_⟩
  · have := h0.cells C rfl rfl t x y θ ht hθ
    rwa [(tphi_values C hθ).1] at this
  -- the values of the first approximation at the time `t_B`
  have t1 : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → C.In (Z0 C) ![C.tB, x, y, θ] =
      ((chi1 ![C.tB, x, y, θ] * U0 θ : ℝ) : ℂ) - θ * C.av (Z0 C) ![C.tB, x, y, θ] := fun C x y θ hθ => by
    rw [h0.tarI C x y θ hθ, (tphi_values C hθ).2.1]
  have t2 : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → Z0 C ![C.tB, x, y, θ] =
      ((chi1 ![C.tB, x, y, θ] * W0 θ : ℝ) : ℂ) := fun C x y θ hθ => by
    rw [h0.tarZ C x y θ hθ, (tphi_values C hθ).2.2]
  induction n with
  | zero =>
    refine ⟨A0, Z0, h0.inX, s0, ?_, h0.tarA, t1, t2, fun C => ?_, ?_⟩
    · refine ((h0.inX.gainP.add h0.inX.gainQ_self).up (by norm_num)).congr (fun C => ?_) fun C => ?_
      · rw [Config.RA_split, h0.eqA]; ring
      · rw [Config.RZ_split, h0.eqZ]; ring
    · intro t x y θ hp
      have hχ : chi1 ![C.tB, x, y, θ] = 1 := chi1_eq_one hp.2.1.le hp.2.2.1.le
      have c1 : A0 C ![t, x, y, θ] = 0 := by
        rw [const_after hp.1 fun s hs => ?_, h0.tarA C x y θ hp.2.2.2]
        obtain ⟨_, _, s3⟩ := Config.sig_last hs.1
        rw [h0.eqA, add_zero]
        change ((C.sigM s : ℝ) : ℂ) * _ = 0
        rw [s3]; simp
      have c2 : Z0 C ![t, x, y, θ] = ((W0 θ : ℝ) : ℂ) := by
        rw [const_after hp.1 fun s hs => ?_, t2 C x y θ hp.2.2.2, hχ, one_mul]
        obtain ⟨_, s2, _⟩ := Config.sig_last hs.1
        rw [h0.eqZ, add_zero]
        change ((C.sigP s : ℝ) : ℂ) * _ = 0
        rw [s2]; simp
      exact ⟨c1, fun hθ => by rw [c2, W0_one hθ.le, Complex.ofReal_one],
        fun hθ => by rw [c2, W0_zero hθ.le, Complex.ofReal_zero]⟩
    · refine (isO_zero_wt (Eventually.of_forall fun C p _ => (C.wf_pos _).le)).congr' fun C => ?_
      rw [sub_self]
  | succ n ih =>
    obtain ⟨A, Z, h⟩ := ih
    -- the correction
    have hS : InY (-(n : ℤ) - 1) (fun C => const (-1) * C.RA C.sigma (A C) (Z C))
        (fun C => const (-1) * C.RZ C.sigma (A C) (Z C)) := h.res.smul (-1)
    have em : ∀ F : Prof, const (-1) * F = -F := fun F => by rw [map_neg, map_one, neg_one_mul]
    have hSs : SymX (fun C => const (-1) * C.RA C.sigma (A C) (Z C))
        (fun C => const (-1) * C.RZ C.sigma (A C) (Z C)) := by
      refine ⟨fun C => ?_, fun C => ?_, fun C => ?_, fun C => ?_⟩ <;> simp only [em] <;> rw [map_neg]
      · rw [Config.RA_conj (h.sym.conjA C) (h.sym.conjZ C) (h.inX.supZ C)]
      · rw [Config.RZ_conj (h.sym.conjA C) (h.sym.conjZ C) (h.inX.supZ C)]
      · rw [Config.RA_rfl4 (h.sym.rflA C) (h.sym.rflZ C) (h.inX.supZ C) (h.inX.perZ C)]
      · rw [Config.RZ_rfl4 (h.sym.rflA C) (h.sym.rflZ C) (h.inX.supZ C) (h.inX.perZ C)]
    obtain ⟨A', Z', h', s'⟩ := exists_solver_sym (φ := fun _ => 0) hS hSs
      (isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)) (fun _ => map_zero _)
      (fun _ => SupZ.zero) (fun _ => map_zero _) (fun _ => map_zero _)
    have ez : ∀ p : Pt 4, (0 : Prof) p = 0 := fun _ => rfl
    have u1 : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → A C ![C.tB, x, y, θ] + A' C ![C.tB, x, y, θ] = 0 :=
      fun C x y θ hθ => by rw [h.tarA C x y θ hθ, h'.tarA C x y θ hθ, add_zero]
    have u2 : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → Z C ![C.tB, x, y, θ] + Z' C ![C.tB, x, y, θ] =
        ((chi1 ![C.tB, x, y, θ] * W0 θ : ℝ) : ℂ) := fun C x y θ hθ => by
      rw [h.tarZ C x y θ hθ, h'.tarZ C x y θ hθ, map_zero, map_zero, ez, add_zero]
    refine ⟨fun C => A C + A' C, fun C => Z C + Z' C, h.inX.add (h'.inX.up (by omega)), ?_, ?_, u1, ?_, u2,
      fun C => ?_, ?_⟩
    · refine ⟨fun C => ?_, fun C => ?_, fun C => ?_, fun C => ?_⟩
      · rw [map_add, h.sym.conjA, s'.conjA]
      · rw [map_add, h.sym.conjZ, s'.conjZ]
      · rw [map_add, h.sym.rflA, s'.rflA]; ring
      · rw [map_add, h.sym.rflZ, s'.rflZ]
    · -- the new residual
      have r1 := h'.inX.gainP.up (b := -((n + 1 : ℕ) : ℤ) - 1) (by push_cast; linarith)
      have r2 := (h.inX.gainQ h'.inX).up (b := -((n + 1 : ℕ) : ℤ) - 1) (by push_cast; linarith)
      have r3 := h'.inX.gainQ_self.up (b := -((n + 1 : ℕ) : ℤ) - 1) (by push_cast; linarith)
      refine ((r1.add r2).add r3).congr (fun C => ?_) fun C => ?_
      · have e1 := Config.RA_split (C := C) (A C) (Z C)
        have e2 := h'.eqA C
        rw [em] at e2
        rw [Config.RA_split, Config.PA_add, Config.QA_add (h.inX.supZ C) (h'.inX.supZ C), map_add,
          Config.In_add]
        linear_combination e1 - e2
      · have e1 := Config.RZ_split (C := C) (A C) (Z C)
        have e2 := h'.eqZ C
        rw [em] at e2
        rw [Config.RZ_split, Config.PZ_add, Config.QZ_add (h.inX.supZ C) (h'.inX.supZ C), map_add,
          map_add, map_add, map_add]
        linear_combination e1 - e2
    · intro C x y θ hθ
      rw [Config.In_add, Config.av_add]
      change C.In (Z C) _ + C.In (Z' C) _ = _ - _ * (C.av (Z C) _ + C.av (Z' C) _)
      rw [h.tarI C x y θ hθ, h'.tarI C x y θ hθ, map_zero, ez]; ring
    · refine core_step (A := A C) (Z := Z C) (u1 C) (u2 C) (fun t x y θ hp ht => ?_)
        (fun t x y θ hp ht => ?_) (h.core C)
      · obtain ⟨_, _, s3⟩ := Config.sig_last ht
        have e1 := congrArg (fun F : Prof => F ![t, x, y, θ]) (Config.RA_split (C := C) (A C) (Z C))
        have e2 := congrArg (fun F : Prof => F ![t, x, y, θ]) (h'.eqA C)
        change C.RA C.sigma (A C) (Z C) ![t, x, y, θ] = (pd 0 (A C) ![t, x, y, θ] -
          ((C.sigM t : ℝ) : ℂ) * C.In (Z C) ![t, x, y, θ]) + _ + _ at e1
        change pd 0 (A' C) ![t, x, y, θ] = ((C.sigM t : ℝ) : ℂ) * C.In (Z' C) ![t, x, y, θ] +
          (-1 : ℂ) * C.RA C.sigma (A C) (Z C) ![t, x, y, θ] at e2
        rw [s3] at e1 e2
        rw [map_add]
        change pd 0 (A C) _ + pd 0 (A' C) _ = _
        rw [e2, e1]; push_cast; ring
      · obtain ⟨_, s2, _⟩ := Config.sig_last ht
        have e1 := congrArg (fun F : Prof => F ![t, x, y, θ]) (Config.RZ_split (C := C) (A C) (Z C))
        have e2 := congrArg (fun F : Prof => F ![t, x, y, θ]) (h'.eqZ C)
        change C.RZ C.sigma (A C) (Z C) ![t, x, y, θ] = (pd 0 (Z C) ![t, x, y, θ] -
          ((C.sigP t : ℝ) : ℂ) * pd 3 (pd 3 (pd 3 (A C))) ![t, x, y, θ]) + _ + _ at e1
        change pd 0 (Z' C) ![t, x, y, θ] = ((C.sigP t : ℝ) : ℂ) * pd 3 (pd 3 (pd 3 (A' C))) ![t, x, y, θ] +
          (-1 : ℂ) * C.RZ C.sigma (A C) (Z C) ![t, x, y, θ] at e2
        rw [s2] at e1 e2
        rw [map_add]
        change pd 0 (Z C) _ + pd 0 (Z' C) _ = _
        rw [e2, e1]; push_cast; ring
    · refine (h.near.add (h'.inX.clA.up (by omega))).congr' fun C => ?_
      ring

end MHD
