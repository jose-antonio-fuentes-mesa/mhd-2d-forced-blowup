/-
Lemma 9.2 of the paper: the properties of the mollifier `𝐒`.
-/
import Mhd.Final.Moll

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The algebra of the linear operators on functions of `(t, x)`. -/
abbrev EndS := Module.End ℂ (SF3 ℂ)

/-- The partial derivatives. -/
def pdl (j : Fin 3) : EndS := (pd j : Derivation ℂ (SF3 ℂ) (SF3 ℂ)).toLinearMap
theorem pdl_apply (j : Fin 3) (F : SF3 ℂ) : pdl j F = pd j F := rfl

/-- The operators `±∂_e^n S_e`. -/
def KK (ε : ℝ) (e : Fin 3) (n : ℕ) : EndS where
  toFun := kK ε e n
  map_add' := kK_add ε e n
  map_smul' c F := kK_const_mul ε e n c F
theorem KK_apply (ε : ℝ) (e : Fin 3) (n : ℕ) (F : SF3 ℂ) : KK ε e n F = kK ε e n F := rfl

section Ops

variable (ε : ℝ) (R : ℕ)

/-- `1 - S_e`. -/
def rS (e : Fin 3) : EndS := 1 - KK ε e 0
/-- `𝐒_e = 1 - (1 - S_e)^R`. -/
def mS (e : Fin 3) : EndS := 1 - rS ε e ^ R
/-- `∑_{j < R} (1 - S_e)^j`. -/
def qS (e : Fin 3) : EndS := ∑ j ∈ Finset.range R, rS ε e ^ j
/-- **The mollifier** `𝐒 = 𝐒_t 𝐒_{x₁} 𝐒_{x₂}`. -/
def Mol : EndS := mS ε R 0 * mS ε R 1 * mS ε R 2

theorem mS_eq (e : Fin 3) : mS ε R e = KK ε e 0 * qS ε R e := by
  have h := mul_neg_geom_sum (rS ε e) R
  have e1 : 1 - rS ε e = KK ε e 0 := by rw [rS, sub_sub_cancel]
  rw [e1] at h
  rw [mS, qS, h]

theorem comm_KK (j e : Fin 3) (n : ℕ) : Commute (pdl j) (KK ε e n) := by
  refine LinearMap.ext fun F => ?_
  exact pd_kK ε e n F j

theorem comm_rS (j e : Fin 3) : Commute (pdl j) (rS ε e) := (Commute.one_right _).sub_right (comm_KK ε j e 0)
theorem comm_mS (j e : Fin 3) : Commute (pdl j) (mS ε R e) :=
  (Commute.one_right _).sub_right ((comm_rS ε j e).pow_right R)
theorem comm_qS (j e : Fin 3) : Commute (pdl j) (qS ε R e) :=
  Commute.sum_right _ _ _ fun i _ => (comm_rS ε j e).pow_right i
theorem comm_Mol (j : Fin 3) : Commute (pdl j) (Mol ε R) :=
  ((comm_mS ε R j 0).mul_right (comm_mS ε R j 1)).mul_right (comm_mS ε R j 2)

/-- The mollifier commutes with the derivatives. -/
theorem pd_Mol (j : Fin 3) (F : SF3 ℂ) : pd j (Mol ε R F) = Mol ε R (pd j F) :=
  congrArg (fun T : EndS => T F) (comm_Mol ε R j).eq
theorem pdw_Mol (w : List (Fin 3)) (F : SF3 ℂ) : pdw w (Mol ε R F) = Mol ε R (pdw w F) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [pdw_cons, ih, pd_Mol, pdw_cons]
theorem pdw_rS (e : Fin 3) (w : List (Fin 3)) (F : SF3 ℂ) : pdw w (rS ε e F) = rS ε e (pdw w F) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [pdw_cons, ih, pdw_cons]; exact congrArg (fun T : EndS => T (pdw w F)) (comm_rS ε j e).eq

end Ops

/-! ### High derivatives: Lemma 9.2 (ii) -/

section High

variable {ε : ℝ} (hε : 0 < ε) (R : ℕ)
include hε

theorem pdl_KK (e : Fin 3) (n : ℕ) : pdl e * KK ε e n = -KK ε e (n + 1) :=
  LinearMap.ext fun F => pd_kK_self hε e n F

omit hε in
/-- The operators `∂^i 𝐒`, up to the sign. -/
def OpM (ε : ℝ) (R a b c : ℕ) : EndS := KK ε 0 a * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2)

omit hε in
theorem OpM_zero : OpM ε R 0 0 0 = Mol ε R := by rw [OpM, Mol, mS_eq, mS_eq, mS_eq]

theorem pdl_OpM (j : Fin 3) (a b c : ℕ) : ∃ a' b' c' : ℕ, a' + b' + c' = a + b + c + 1 ∧
    pdl j * OpM ε R a b c = -OpM ε R a' b' c' := by
  have h0 := fun e n => (comm_KK ε j e n).eq
  have h1 := fun e => (comm_qS ε R j e).eq
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · refine ⟨a + 1, b, c, by ring, ?_⟩
    have e : pdl 0 * (KK ε 0 a * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2)) =
        (pdl 0 * KK ε 0 a) * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by noncomm_ring
    rw [OpM, e, pdl_KK hε, OpM]; noncomm_ring
  · refine ⟨a, b + 1, c, by ring, ?_⟩
    have e : pdl 1 * (KK ε 0 a * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2)) =
        KK ε 0 a * qS ε R 0 * ((pdl 1 * KK ε 1 b) * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by
      calc _ = (pdl 1 * KK ε 0 a) * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by noncomm_ring
        _ = KK ε 0 a * (pdl 1 * qS ε R 0) * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by
            rw [h0]; noncomm_ring
        _ = _ := by rw [h1]; noncomm_ring
    rw [OpM, e, pdl_KK hε, OpM]; noncomm_ring
  · refine ⟨a, b, c + 1, by ring, ?_⟩
    have e : pdl 2 * (KK ε 0 a * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2)) =
        KK ε 0 a * qS ε R 0 * (KK ε 1 b * qS ε R 1) * ((pdl 2 * KK ε 2 c) * qS ε R 2) := by
      calc _ = (pdl 2 * KK ε 0 a) * qS ε R 0 * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by noncomm_ring
        _ = KK ε 0 a * (pdl 2 * qS ε R 0) * (KK ε 1 b * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by
            rw [h0]; noncomm_ring
        _ = KK ε 0 a * qS ε R 0 * ((pdl 2 * KK ε 1 b) * qS ε R 1) * (KK ε 2 c * qS ε R 2) := by
            rw [h1]; noncomm_ring
        _ = KK ε 0 a * qS ε R 0 * (KK ε 1 b * (pdl 2 * qS ε R 1)) * (KK ε 2 c * qS ε R 2) := by
            rw [h0]; noncomm_ring
        _ = _ := by rw [h1]; noncomm_ring
    rw [OpM, e, pdl_KK hε, OpM]; noncomm_ring

theorem pdw_OpM (w : List (Fin 3)) : ∃ (σ : ℂ) (a b c : ℕ), ‖σ‖ = 1 ∧ a + b + c = w.length ∧
    ∀ G, pdw w (Mol ε R G) = σ • OpM ε R a b c G := by
  induction w with
  | nil => exact ⟨1, 0, 0, 0, norm_one, rfl, fun G => by rw [OpM_zero, one_smul]; rfl⟩
  | cons j w ih =>
    obtain ⟨σ, a, b, c, h1, h2, h3⟩ := ih
    obtain ⟨a', b', c', h4, h5⟩ := pdl_OpM hε R j a b c
    refine ⟨-σ, a', b', c', by rw [norm_neg, h1], by rw [h4, h2, List.length_cons], fun G => ?_⟩
    have h6 := congrArg (fun T : EndS => T G) h5
    change pd j (OpM ε R a b c G) = -(OpM ε R a' b' c' G) at h6
    have h7 : pd j (σ • OpM ε R a b c G) = σ • pd j (OpM ε R a b c G) := (pdl j).map_smul σ _
    rw [pdw_cons, h3, h7, h6, smul_neg, neg_smul]

omit hε in
/-- The norm of `∑ (1 - S_e)^j`. -/
def qR (R : ℕ) : ℝ := ∑ j ∈ Finset.range R, (1 + bB 0) ^ j

omit hε in
theorem qR_nonneg : 0 ≤ qR R := Finset.sum_nonneg fun j _ => by have := one_le_bB 0; positivity

theorem norm_rS_pow (e : Fin 3) (j : ℕ) {F : SF3 ℂ} {K : ℝ} (h : ∀ q, ‖F q‖ ≤ K) (p : Pt 3) :
    ‖(rS ε e ^ j) F p‖ ≤ (1 + bB 0) ^ j * K := by
  have hB := one_le_bB 0
  induction j generalizing p with
  | zero => rw [pow_zero, pow_zero, one_mul]; exact h p
  | succ j ih =>
    have e1 : (rS ε e ^ (j + 1)) F = (rS ε e ^ j) F - kK ε e 0 ((rS ε e ^ j) F) := by
      rw [pow_succ']; rfl
    have h2 := norm_kK_le hε e (le_refl 0) ih p
    rw [pow_zero, one_mul] at h2
    rw [e1]
    calc _ ≤ ‖(rS ε e ^ j) F p‖ + ‖kK ε e 0 ((rS ε e ^ j) F) p‖ := norm_sub_le _ _
      _ ≤ (1 + bB 0) ^ j * K + bB 0 * ((1 + bB 0) ^ j * K) := add_le_add (ih p) h2
      _ = _ := by rw [pow_succ]; ring

theorem norm_qS_le (e : Fin 3) {F : SF3 ℂ} {K : ℝ} (h : ∀ q, ‖F q‖ ≤ K) (p : Pt 3) : ‖qS ε R e F p‖ ≤ qR R * K := by
  have e1 : qS ε R e F p = ∑ j ∈ Finset.range R, (rS ε e ^ j) F p := by
    rw [qS, LinearMap.sum_apply, SF.sum_apply]
  rw [e1, qR, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun j _ => norm_rS_pow hε e j h p

omit hε in
/-- The constant in Lemma 9.2 (ii). -/
def cM (R n : ℕ) : ℝ := (bB n * qR R) ^ 3

/-- **Lemma 9.2 (ii):** a bound for the derivatives of all the orders. -/
theorem norm_pdw_Mol_le (w : List (Fin 3)) {G : SF3 ℂ} {K : ℝ} (h : ∀ q, ‖G q‖ ≤ K) (p : Pt 3) :
    ‖pdw w (Mol ε R G) p‖ ≤ cM R w.length * ε⁻¹ ^ w.length * K := by
  obtain ⟨σ, a, b, c, h1, h2, h3⟩ := pdw_OpM hε R w
  set n := w.length with hn
  have hB := one_le_bB n
  have hq := qR_nonneg R
  have hi := inv_pos.2 hε
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
  have k1 := norm_qS_le hε R 2 h
  have k2 := norm_kK_le hε 2 (n := c) (m := n) (by omega) k1
  have k3 := norm_qS_le hε R 1 k2
  have k4 := norm_kK_le hε 1 (n := b) (m := n) (by omega) k3
  have k5 := norm_qS_le hε R 0 k4
  have k6 := norm_kK_le hε 0 (n := a) (m := n) (by omega) k5 p
  rw [h3]
  change ‖σ * OpM ε R a b c G p‖ ≤ _
  rw [norm_mul, h1, one_mul]
  refine k6.trans (le_of_eq ?_)
  have e : ε⁻¹ ^ n = ε⁻¹ ^ a * ε⁻¹ ^ b * ε⁻¹ ^ c := by rw [← pow_add, ← pow_add, h2]
  rw [e, cM]; ring

end High

/-! ### Locality and symmetries: Lemma 9.2 (iii) -/

section Local

variable {ε : ℝ} (hε : 0 < ε)
include hε

/-- `(1 - S_e)^j` vanishes where the function is locally constant. -/
theorem rS_pow_local (e : Fin 3) (j : ℕ) {F : SF3 ℂ} {c : ℂ} {p : Pt 3}
    (h : ∀ s : ℝ, |s| ≤ (j + 1) * (ε / 2) → F (p + s • (Pi.single e (1 : ℝ) : Pt 3)) = c) :
    (rS ε e ^ (j + 1)) F p = 0 := by
  induction j generalizing F c p with
  | zero =>
    rw [zero_add, pow_one]
    change F p - kK ε e 0 F p = 0
    rw [kK_const hε e fun s hs => h s (by simpa using hs)]
    have := h 0 (by rw [abs_zero]; positivity)
    rw [zero_smul, add_zero] at this
    rw [this, sub_self]
  | succ j ih =>
    rw [pow_succ]
    change (rS ε e ^ (j + 1)) (rS ε e F) p = 0
    refine ih (c := 0) fun s hs => ?_
    change F _ - kK ε e 0 F _ = 0
    have h1 : ∀ s' : ℝ, |s'| ≤ ε / 2 →
        F (p + s • (Pi.single e (1 : ℝ) : Pt 3) + s' • (Pi.single e (1 : ℝ) : Pt 3)) = c := fun s' hs' => by
      rw [add_assoc, ← add_smul]
      refine h _ ((abs_add_le _ _).trans ?_)
      push_cast; linarith
    rw [kK_const hε e h1]
    have h2 := h1 0 (by rw [abs_zero]; positivity)
    rw [zero_smul, add_zero] at h2
    rw [h2, sub_self]

theorem mS_local {R : ℕ} (hR : 1 ≤ R) (e : Fin 3) {F : SF3 ℂ} {c : ℂ} {p : Pt 3}
    (h : ∀ s : ℝ, |s| ≤ R * (ε / 2) → F (p + s • (Pi.single e (1 : ℝ) : Pt 3)) = c) : mS ε R e F p = c := by
  obtain ⟨j, rfl⟩ : ∃ j, R = j + 1 := ⟨R - 1, by omega⟩
  change F p - (rS ε e ^ (j + 1)) F p = c
  rw [rS_pow_local hε e j fun s hs => h s (by push_cast; exact hs), sub_zero]
  have := h 0 (by rw [abs_zero]; positivity)
  rwa [zero_smul, add_zero] at this

/-- **The mollifier leaves the constants invariant, and it is local.** -/
theorem Mol_local {R : ℕ} (hR : 1 ≤ R) {F : SF3 ℂ} {c : ℂ} {p : Pt 3}
    (h : ∀ q : Pt 3, (∀ i, |q i - p i| ≤ R * (ε / 2)) → F q = c) : Mol ε R F p = c := by
  have hr : 0 ≤ (R : ℝ) * (ε / 2) := by positivity
  have hs : ∀ (q : Pt 3) (e i : Fin 3) (s : ℝ), (q + s • (Pi.single e (1 : ℝ) : Pt 3)) i = q i + if i = e then s else 0 := by
    intro q e i s
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  change mS ε R 0 (mS ε R 1 (mS ε R 2 F)) p = c
  refine mS_local hε hR 0 fun s0 h0 => mS_local hε hR 1 fun s1 h1 => mS_local hε hR 2 fun s2 h2 => h _ fun i => ?_
  rw [hs, hs, hs]
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

omit hε in
theorem conj_kK (e : Fin 3) (F : SF3 ℂ) : SF.conj (kK ε e 0 F) = kK ε e 0 (SF.conj F) := by
  ext p
  rw [conj_apply, kK_apply, kK_apply]
  have hi : IntervalIntegrable (fun s => ((itd 0 (mk ε) s : ℝ) : ℂ) * F (p + s • (Pi.single e (1 : ℝ) : Pt 3)))
      volume (-(ε / 2)) (ε / 2) :=
    ((Complex.continuous_ofReal.comp (mk ε).continuous).mul (cont_line F e p)).intervalIntegrable _ _
  have h := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := volume) (a := -(ε / 2)) (b := ε / 2) hi
  refine h.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
  change (starRingEnd ℂ) _ = _ * (starRingEnd ℂ) _
  rw [map_mul, Complex.conj_ofReal]

omit hε in
theorem rfl3_kK (e : Fin 3) (F : SF3 ℂ) : rfl3 (kK ε e 0 F) = kK ε e 0 (rfl3 F) := by
  ext p
  obtain ⟨t, x, y, rfl⟩ := pt3_cases p
  rw [rfl3_vec, kK_apply, kK_apply]
  have hv : ∀ (e : Fin 3) (t x y s : ℝ), (![t, x, y] + s • (Pi.single e (1 : ℝ) : Pt 3) : Pt 3) =
      ![t + if e = 0 then s else 0, x + if e = 1 then s else 0, y + if e = 2 then s else 0] := by
    intro e t x y s
    ext i
    fin_cases e <;> fin_cases i <;> simp
  simp only [hv, rfl3_vec]
  by_cases he : e = 0
  · subst he; simp
  · have h1 : ∀ s : ℝ, (if e = 0 then s else 0) = 0 := fun s => ite_eq_right he
    have hm : ∀ s, itd 0 (mk ε) (-s) = itd 0 (mk ε) s := fun s => by
      change mk ε (-s) = mk ε s
      rw [mk_apply, mk_apply, mul_neg, bet_neg]
    have h2 := intervalIntegral.integral_comp_neg (a := -(ε / 2)) (b := ε / 2) (fun s =>
      ((itd 0 (mk ε) s : ℝ) : ℂ) * F ![t + if e = 0 then s else 0, -x + if e = 1 then s else 0,
        -y + if e = 2 then s else 0])
    rw [neg_neg] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hm, h1]
    congr 2
    ext i
    fin_cases i
    · rfl
    · change -x + (if e = 1 then -s else 0) = -(x + if e = 1 then s else 0)
      split_ifs <;> ring
    · change -y + (if e = 2 then -s else 0) = -(y + if e = 2 then s else 0)
      split_ifs <;> ring

omit hε in
/-- An additive operator which commutes with `S_e` commutes with the mollifier. -/
theorem Mol_comm {φ : SF3 ℂ →+ SF3 ℂ} (h : ∀ e F, φ (kK ε e 0 F) = kK ε e 0 (φ F)) (R : ℕ) (F : SF3 ℂ) :
    φ (Mol ε R F) = Mol ε R (φ F) := by
  have h1 : ∀ e F, φ (rS ε e F) = rS ε e (φ F) := fun e F => by
    change φ (F - kK ε e 0 F) = φ F - kK ε e 0 (φ F)
    rw [map_sub, h]
  have h2 : ∀ e (j : ℕ) F, φ ((rS ε e ^ j) F) = (rS ε e ^ j) (φ F) := fun e j => by
    induction j with
    | zero => intro F; rfl
    | succ j ih =>
      intro F
      rw [pow_succ]
      change φ ((rS ε e ^ j) (rS ε e F)) = (rS ε e ^ j) (rS ε e (φ F))
      rw [ih, h1]
  have h3 : ∀ e F, φ (mS ε R e F) = mS ε R e (φ F) := fun e F => by
    change φ (F - (rS ε e ^ R) F) = φ F - (rS ε e ^ R) (φ F)
    rw [map_sub, h2]
  change φ (mS ε R 0 (mS ε R 1 (mS ε R 2 F))) = mS ε R 0 (mS ε R 1 (mS ε R 2 (φ F)))
  rw [h3, h3, h3]

omit hε in
theorem conj_Mol (R : ℕ) (F : SF3 ℂ) : SF.conj (Mol ε R F) = Mol ε R (SF.conj F) :=
  Mol_comm (φ := (SF.conj : SF3 ℂ →+* SF3 ℂ).toAddMonoidHom) conj_kK R F
omit hε in
theorem rfl3_Mol (R : ℕ) (F : SF3 ℂ) : rfl3 (Mol ε R F) = Mol ε R (rfl3 F) :=
  Mol_comm (φ := (rfl3 : SF3 ℂ →+* SF3 ℂ).toAddMonoidHom) rfl3_kK R F

end Local

/-! ### The error of the mollification: Lemma 9.2 (i) -/

/-- The class of functions which are bounded for all `(t, x)`; the derivatives cost `Λ^c`. -/
def frU {k : ℕ} (c : ℕ) : Frame k 3 where
  R _ := univ
  cost C _ := C.Λ ^ c
  cost_pos C _ := pow_pos C.Λ_pos c

section Err

variable {k : ℕ} {c : ℕ} {a : ℤ} {F : Fam k 3 ℂ}

theorem wcostU (C : Config k) (c : ℕ) (w : List (Fin 3)) : wcost ((frU c).cost C) w = (C.Λ ^ c) ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [wcost_cons, ih, List.length_cons, pow_succ, mul_comm]; rfl

/-- The scale `ε` of the mollifier. -/
def epsM (c : ℕ) (C : Config k) : ℝ := (C.Λ ^ c * C.Λ)⁻¹
theorem epsM_pos (c : ℕ) (C : Config k) : 0 < epsM c C := inv_pos.2 (mul_pos (pow_pos C.Λ_pos c) C.Λ_pos)

theorem IsO.rS (h : IsO (frU c) F (Wt a one1)) (e : Fin 3) :
    IsO (frU c) (fun C => MHD.rS (epsM c C) e (F C)) (Wt (a - 1) one1) := by
  intro w
  obtain ⟨N, hN⟩ := h (e :: w)
  refine ⟨N + 1, ?_⟩
  filter_upwards [hN, ev_const_le_L (k := k) (bB 0)] with C h1 h2 p _
  have hz := Λz_pos C a
  have hL := pow_pos C.L_pos N
  have hc := pow_pos C.Λ_pos c
  have hΛ := C.Λ_pos
  have h3 := norm_sub_kK_le (epsM_pos c C) e (F := pdw w (F C)) (M := (C.Λ ^ c) ^ (w.length + 1) * C.L ^ N * C.Λ ^ a)
    (fun q => by
      have := h1 q (mem_univ _)
      rw [wcostU, Wt_one, List.length_cons, pdw_cons] at this
      exact this) p
  rw [pdw_rS, wcostU, Wt_one]
  change ‖(pdw w (F C) - kK (epsM c C) e 0 (pdw w (F C))) p‖ ≤ _
  refine h3.trans ?_
  have e1 : C.Λ ^ (a - 1) = C.Λ ^ a * C.Λ⁻¹ := by rw [zpow_sub₀ hΛ.ne', zpow_one, div_eq_mul_inv]
  have hp := pow_pos hc w.length
  rw [epsM, e1]
  calc bB 0 * (C.Λ ^ c * C.Λ)⁻¹ * ((C.Λ ^ c) ^ (w.length + 1) * C.L ^ N * C.Λ ^ a)
      = bB 0 * ((C.Λ ^ c) ^ w.length * C.L ^ N * (C.Λ ^ a * C.Λ⁻¹)) := by
        rw [pow_succ]; field_simp
    _ ≤ C.L * ((C.Λ ^ c) ^ w.length * C.L ^ N * (C.Λ ^ a * C.Λ⁻¹)) := by
        have := inv_pos.2 hΛ
        gcongr
    _ = _ := by ring

theorem IsO.rS_pow (h : IsO (frU c) F (Wt a one1)) (e : Fin 3) (j : ℕ) :
    IsO (frU c) (fun C => (MHD.rS (epsM c C) e ^ j) (F C)) (Wt (a - j) one1) := by
  induction j with
  | zero => exact (h.of_eq (by simp)).congr' fun C => rfl
  | succ j ih =>
    refine ((ih.rS e).of_eq (by push_cast; ring)).congr' fun C => ?_
    rw [pow_succ']; rfl

theorem IsO.mS_sub (h : IsO (frU c) F (Wt a one1)) (e : Fin 3) (R : ℕ) :
    IsO (frU c) (fun C => MHD.mS (epsM c C) R e (F C) - F C) (Wt (a - R) one1) :=
  (h.rS_pow e R).neg.congr' fun C => by
    change _ = (F C - (MHD.rS (epsM c C) e ^ R) (F C)) - F C
    ring

theorem IsO.mS (h : IsO (frU c) F (Wt a one1)) (e : Fin 3) (R : ℕ) :
    IsO (frU c) (fun C => MHD.mS (epsM c C) R e (F C)) (Wt a one1) :=
  (((h.mS_sub e R).up (by linarith [(Nat.cast_nonneg R : (0 : ℤ) ≤ R)])).add h).congr' fun C => by ring

/-- **Lemma 9.2 (i).** -/
theorem IsO.Mol_sub (h : IsO (frU c) F (Wt a one1)) (R : ℕ) :
    IsO (frU c) (fun C => Mol (epsM c C) R (F C) - F C) (Wt (a - R) one1) := by
  have h2 := h.mS 2 R
  have h1 := h2.mS 1 R
  refine (((h1.mS_sub 0 R).add (h2.mS_sub 1 R)).add (h.mS_sub 2 R)).congr' fun C => ?_
  change _ = MHD.mS (epsM c C) R 0 (MHD.mS (epsM c C) R 1 (MHD.mS (epsM c C) R 2 (F C))) - F C
  ring

end Err

end MHD
