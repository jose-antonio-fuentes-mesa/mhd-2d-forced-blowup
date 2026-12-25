/-
Section 5.2 of the paper: the average `𝖬F` and the primitive `𝖨F` with zero average of a function
which is `P`-periodic in the phase `θ`; translations in `θ`; the reflection `(z, θ) ↦ (-z, -θ)`.
-/
import Mhd.Phase.PullBack

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Translations in `θ` -/

/-- The translation `F(t, z, θ + b(t))`. -/
def shT (b : SF ℝ ℝ) : SF (Pt 4) 𝕜 →+* SF (Pt 4) 𝕜 := subst ![X 0, X 1, X 2, X 3 + lift 0 b]

theorem shT_apply (b : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) (p : Pt 4) :
    shT b F p = F ![p 0, p 1, p 2, p 3 + b (p 0)] := by
  rw [shT, subst_apply]
  congr 1
  ext i; fin_cases i <;> rfl

theorem pt4_eta (p : Pt 4) : ![p 0, p 1, p 2, p 3] = p := by ext i; fin_cases i <;> rfl

theorem pt4_cases (p : Pt 4) : ∃ t x y θ : ℝ, p = ![t, x, y, θ] := ⟨_, _, _, _, (pt4_eta p).symm⟩

theorem shT_vec (b : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) (t x y θ : ℝ) :
    shT b F ![t, x, y, θ] = F ![t, x, y, θ + b t] := shT_apply b F _

theorem add_e3 (p : Pt 4) (s : ℝ) : p + s • Pi.single 3 (1 : ℝ) = ![p 0, p 1, p 2, p 3 + s] := by
  ext i; fin_cases i <;> simp

theorem update_three (p : Pt 4) (x : ℝ) : Function.update p 3 x = ![p 0, p 1, p 2, x] := by
  ext i; fin_cases i <;> simp

theorem pd_shT_ne (b : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) {i : Fin 4} (hi : i ≠ 0) :
    pd i (shT b F) = shT b (pd i F) := by
  rw [shT, pd_subst, Fin.sum_univ_four]
  have h : pd i (lift 0 b : SF (Pt 4) ℝ) = 0 := pd_lift_ne (Ne.symm hi) b
  change _ * ofReal (pd i (X 0)) + _ * ofReal (pd i (X 1)) + _ * ofReal (pd i (X 2)) +
    _ * ofReal (pd i (X 3 + lift 0 b)) = _
  rw [map_add, h, add_zero]
  fin_cases i
  · exact absurd rfl hi
  · simp [pd_X]
  · simp [pd_X]
  · simp [pd_X]

theorem pd0_shT (b : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) :
    pd 0 (shT b F) = shT b (pd 0 F) + ofReal (lift 0 (d1 b)) * shT b (pd 3 F) := by
  rw [shT, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd 0 (X 0)) + _ * ofReal (pd 0 (X 1)) + _ * ofReal (pd 0 (X 2)) +
    _ * ofReal (pd 0 (X 3 + lift 0 b)) = _
  rw [map_add, pd_lift_self]
  simp [pd_X, mul_comm]

theorem shT_shT (b c : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) : shT b (shT c F) = shT (b + c) F := by
  ext p
  simp only [shT_apply]
  congr 1
  ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · change p 3 + b (p 0) + c (p 0) = p 3 + (b (p 0) + c (p 0)); ring

theorem shT_zero (F : SF (Pt 4) 𝕜) : shT 0 F = F := by
  ext p
  rw [shT_apply]
  simp only [coe_zero, Pi.zero_apply, add_zero, pt4_eta]

theorem Slow.shT {F : SF (Pt 4) 𝕜} (h : Slow F) (b : SF ℝ ℝ) : shT b F = F := by
  ext p
  rw [shT_apply, h.eval _ _ _ _ (p 3), pt4_eta]

/-- `F` is `P`-periodic in `θ`. -/
def PerT (P : ℝ) (F : SF (Pt 4) 𝕜) : Prop := shT (const P) F = F

variable {P : ℝ} {F G : SF (Pt 4) 𝕜}

theorem perT_iff : PerT P F ↔ ∀ p : Pt 4, F ![p 0, p 1, p 2, p 3 + P] = F p := by
  constructor
  · intro h p
    conv_rhs => rw [← h]
    rw [shT_apply]; rfl
  · intro h
    ext p
    rw [shT_apply]; exact h p

theorem perT_iff' : PerT P F ↔ ∀ t x y θ : ℝ, F ![t, x, y, θ + P] = F ![t, x, y, θ] := by
  rw [perT_iff]
  constructor
  · intro h t x y θ; exact h ![t, x, y, θ]
  · intro h p
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    exact h t x y θ

theorem PerT.add (h : PerT P F) (h' : PerT P G) : PerT P (F + G) := by rw [PerT, map_add, h, h']
theorem PerT.sub (h : PerT P F) (h' : PerT P G) : PerT P (F - G) := by rw [PerT, map_sub, h, h']
theorem PerT.neg (h : PerT P F) : PerT P (-F) := by rw [PerT, map_neg, h]
theorem PerT.mul (h : PerT P F) (h' : PerT P G) : PerT P (F * G) := by rw [PerT, map_mul, h, h']
theorem PerT.zero : PerT P (0 : SF (Pt 4) 𝕜) := map_zero _
theorem PerT.sum {ι : Type*} {s : Finset ι} {F : ι → SF (Pt 4) 𝕜} (h : ∀ i ∈ s, PerT P (F i)) :
    PerT P (∑ i ∈ s, F i) := by
  rw [PerT, map_sum]; exact Finset.sum_congr rfl h
theorem Slow.perT (h : Slow F) : PerT P F := h.shT _
theorem PerT.pd (h : PerT P F) (i : Fin 4) : PerT P (pd i F) := by
  by_cases hi : i = 0
  · subst hi
    have h1 := pd0_shT (const P) F
    rw [h, d1, D_const] at h1
    simp only [map_zero, zero_mul, add_zero] at h1
    exact h1.symm
  · rw [PerT, ← pd_shT_ne _ _ hi, h]
theorem PerT.conj (h : PerT P F) : PerT P (SF.conj F) := by
  have : shT (SF.const P) (SF.conj F) = SF.conj (shT (SF.const P) F) := rfl
  rw [PerT, this, h]
theorem PerT.ofReal {f : SF (Pt 4) ℝ} (h : PerT P f) : PerT P (ofReal f : SF (Pt 4) 𝕜) := by
  have : shT (SF.const P) (SF.ofReal f : SF (Pt 4) 𝕜) = SF.ofReal (shT (SF.const P) f) := rfl
  rw [PerT, this, h]

/-- The translations commute with each other. -/
theorem PerT.shT (h : PerT P F) (b : SF ℝ ℝ) : PerT P (shT b F) := by
  rw [PerT, shT_shT, add_comm, ← shT_shT, h]

/-! ### Convolutions in `θ` -/

theorem kerOp3_apply (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) (p : Pt 4) :
    kerOp 3 a b K F p = ∫ s in a..b, K s * F ![p 0, p 1, p 2, p 3 + s] := by
  rw [kerOp_apply]; simp only [add_e3]

theorem kerOp3_vec (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) (t x y θ : ℝ) :
    kerOp 3 a b K F ![t, x, y, θ] = ∫ s in a..b, K s * F ![t, x, y, θ + s] := kerOp3_apply a b K F _

/-- Slow functions are constants for the convolutions in `θ`. -/
theorem kerOp3_slow_mul {f : SF (Pt 4) 𝕜} (hf : Slow f) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) :
    kerOp 3 a b K (f * F) = f * kerOp 3 a b K F := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have e : ∀ q, (f * F) q = f q * F q := fun _ => rfl
  have e' : ∀ q, (f * kerOp 3 a b K F) q = f q * kerOp 3 a b K F q := fun _ => rfl
  rw [e', kerOp3_vec, kerOp3_vec, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [e]
  rw [hf.eval t x y (θ + s) θ]
  ring

theorem kerOp3_shT (b₀ : SF ℝ ℝ) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) :
    kerOp 3 a b K (shT b₀ F) = shT b₀ (kerOp 3 a b K F) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [kerOp3_vec, shT_vec, kerOp3_vec]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [shT_vec]
  rw [add_right_comm]

theorem PerT.kerOp (h : PerT P F) (a b : ℝ) (K : SF ℝ 𝕜) : PerT P (kerOp 3 a b K F) := by
  rw [PerT, ← kerOp3_shT, h]

theorem hasDerivAt_e3 (F : SF (Pt 4) 𝕜) (p : Pt 4) (s : ℝ) :
    HasDerivAt (fun s : ℝ => F ![p 0, p 1, p 2, p 3 + s]) (pd 3 F ![p 0, p 1, p 2, p 3 + s]) s := by
  have h1 : HasDerivAt (fun s : ℝ => (![p 0, p 1, p 2, p 3 + s] : Pt 4)) (Pi.single 3 1) s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const s (p 0)
    · simpa using hasDerivAt_const s (p 1)
    · simpa using hasDerivAt_const s (p 2)
    · simpa using (hasDerivAt_id' s).const_add (p 3)
  exact (F.differentiableAt _).hasFDerivAt.comp_hasDerivAt s h1

theorem continuous_e3 (F : SF (Pt 4) 𝕜) (p : Pt 4) :
    Continuous fun s : ℝ => F ![p 0, p 1, p 2, p 3 + s] :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_e3 F p s).continuousAt

/-- Integration by parts. -/
theorem kerOp3_pd3 (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) (p : Pt 4) :
    kerOp 3 a b K (pd 3 F) p = K b * F ![p 0, p 1, p 2, p 3 + b] - K a * F ![p 0, p 1, p 2, p 3 + a] -
      kerOp 3 a b (d1 K) F p := by
  rw [kerOp3_apply, kerOp3_apply]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun s => K s) (u' := fun s => d1 K s) (v := fun s => F ![p 0, p 1, p 2, p 3 + s])
    (v' := fun s => pd 3 F ![p 0, p 1, p 2, p 3 + s]) (fun s _ => K.hasDerivAt s)
    (fun s _ => hasDerivAt_e3 F p s) ((d1 K).continuous.intervalIntegrable _ _)
    ((continuous_e3 _ p).intervalIntegrable _ _)
  exact h

theorem kerOp3_const_ker (a b : ℝ) (c : 𝕜) (F : SF (Pt 4) 𝕜) (p : Pt 4) :
    kerOp 3 a b (const c) F p = c * ∫ s in a..b, F ![p 0, p 1, p 2, p 3 + s] := by
  rw [kerOp3_apply, ← intervalIntegral.integral_const_mul]; rfl

theorem intervalIntegrable_ker (i : Fin 4) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) (p : Pt 4) :
    IntervalIntegrable (fun s => K s * F (p + s • Pi.single i (1 : ℝ))) volume a b := by
  have h1 : Continuous fun s : ℝ => p + s • (Pi.single i (1 : ℝ) : Pt 4) := by fun_prop
  exact (K.continuous.mul (F.continuous.comp h1)).intervalIntegrable _ _

theorem conj_kerOp (i : Fin 4) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) :
    SF.conj (kerOp i a b K F) = kerOp i a b (SF.conj K) (SF.conj F) := by
  ext p
  rw [conj_apply, kerOp_apply, kerOp_apply]
  have h := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := volume) (a := a) (b := b) (intervalIntegrable_ker i a b K F p)
  refine h.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
  exact map_mul (starRingEnd 𝕜) _ _

theorem kerOp_ofReal (i : Fin 4) (a b : ℝ) (K : SF ℝ ℝ) (F : SF (Pt 4) ℝ) :
    kerOp i a b (SF.ofReal K) (SF.ofReal F : SF (Pt 4) 𝕜) = SF.ofReal (kerOp i a b K F) := by
  ext p
  rw [ofReal_apply, kerOp_apply, kerOp_apply]
  have h := (RCLike.ofRealCLM (K := 𝕜)).intervalIntegral_comp_comm
    (μ := volume) (a := a) (b := b) (intervalIntegrable_ker i a b K F p)
  refine Eq.trans (intervalIntegral.integral_congr fun s _ => ?_) h
  exact (RCLike.ofReal_mul _ _).symm

theorem kerOp_neg (i : Fin 4) (a b : ℝ) (K : SF ℝ 𝕜) (F : SF (Pt 4) 𝕜) :
    kerOp i a b K (-F) = -kerOp i a b K F := by
  have h := kerOp_const_mul i a b K (-1 : 𝕜) F
  have e : ∀ G : SF (Pt 4) 𝕜, const (-1 : 𝕜) * G = -G := fun G => by
    rw [map_neg, map_one, neg_mul, one_mul]
  rwa [e, e] at h

theorem kerOp_sub (i : Fin 4) (a b : ℝ) (K : SF ℝ 𝕜) (F G : SF (Pt 4) 𝕜) :
    kerOp i a b K (F - G) = kerOp i a b K F - kerOp i a b K G := by
  rw [sub_eq_add_neg, kerOp_add, kerOp_neg, ← sub_eq_add_neg]

/-! ### The reflection -/

/-- `F(t, -z, -θ)`. -/
def rfl4 : SF (Pt 4) 𝕜 →+* SF (Pt 4) 𝕜 := subst ![X 0, -X 1, -X 2, -X 3]

theorem rfl4_apply (F : SF (Pt 4) 𝕜) (p : Pt 4) : rfl4 F p = F (Config.refl4 p) := by
  rw [rfl4, subst_apply]
  congr 1
  ext i; fin_cases i <;> rfl

theorem rfl4_vec (F : SF (Pt 4) 𝕜) (t x y θ : ℝ) : rfl4 F ![t, x, y, θ] = F ![t, -x, -y, -θ] :=
  rfl4_apply F _

theorem refl4_refl4 (p : Pt 4) : Config.refl4 (Config.refl4 p) = p := by
  ext i; fin_cases i <;> simp [Config.refl4]

@[simp] theorem rfl4_rfl4 (F : SF (Pt 4) 𝕜) : rfl4 (rfl4 F) = F := by
  ext p; rw [rfl4_apply, rfl4_apply, refl4_refl4]

theorem pd0_rfl4 (F : SF (Pt 4) 𝕜) : pd 0 (rfl4 F) = rfl4 (pd 0 F) := by
  rw [rfl4, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd 0 (X 0)) + _ * ofReal (pd 0 (-X 1)) + _ * ofReal (pd 0 (-X 2)) +
    _ * ofReal (pd 0 (-X 3)) = _
  simp [pd_X]

theorem pd_rfl4_ne (F : SF (Pt 4) 𝕜) {i : Fin 4} (hi : i ≠ 0) : pd i (rfl4 F) = -rfl4 (pd i F) := by
  rw [rfl4, pd_subst, Fin.sum_univ_four]
  change _ * ofReal (pd i (X 0)) + _ * ofReal (pd i (-X 1)) + _ * ofReal (pd i (-X 2)) +
    _ * ofReal (pd i (-X 3)) = _
  fin_cases i
  · exact absurd rfl hi
  · simp [pd_X]
  · simp [pd_X]
  · simp [pd_X]

theorem rfl4_conj (F : SF (Pt 4) 𝕜) : rfl4 (SF.conj F) = SF.conj (rfl4 F) := rfl
theorem rfl4_ofReal (F : SF (Pt 4) ℝ) : rfl4 (SF.ofReal F : SF (Pt 4) 𝕜) = SF.ofReal (rfl4 F) := rfl
theorem rfl4_lift0 (f : SF ℝ 𝕜) : rfl4 (lift 0 f) = lift 0 f := rfl

theorem PerT.rfl4 (h : PerT P F) : PerT P (rfl4 F) := by
  rw [perT_iff'] at h ⊢
  intro t x y θ
  rw [rfl4_vec, rfl4_vec, ← h t (-x) (-y) (-(θ + P))]
  congr 2
  ring_nf

/-- The reflection of a convolution of a periodic function. -/
theorem kerOp3_rfl4 (h : PerT P F) {K K' : SF ℝ 𝕜} (hK : ∀ s, K' s = K (P - s)) :
    kerOp 3 0 P K (rfl4 F) = rfl4 (kerOp 3 0 P K' F) := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  rw [rfl4_vec, kerOp3_vec, kerOp3_vec]
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := P)
    (fun s => K' s * F ![t, -x, -y, -θ + s]) P
  rw [sub_self, sub_zero] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [rfl4_vec]
  rw [hK, sub_sub_cancel, ← perT_iff'.1 h t (-x) (-y) (-(θ + s))]
  congr 3
  ring_nf

namespace Config

variable {k : ℕ} (C : Config k)

/-! ### The operators `𝖬` and `𝖨` -/

/-- The kernel `s/P - 1/2`. -/
def Kin : SF ℝ 𝕜 := SF.ofReal (SF.const C.P⁻¹ * ⟨fun s => s, contDiff_id⟩ - SF.const (1 / 2))

theorem Kin_apply (s : ℝ) : (C.Kin : SF ℝ 𝕜) s = ((C.P⁻¹ * s - 1 / 2 : ℝ) : 𝕜) := rfl

theorem d1_Kin : d1 (C.Kin : SF ℝ 𝕜) = const ((C.P⁻¹ : ℝ) : 𝕜) := by
  rw [Kin, d1, D_ofReal, map_sub, D_const, sub_zero, D_mul, D_const, mul_zero, add_zero]
  have : D (1 : ℝ) (⟨fun s => s, contDiff_id⟩ : SF ℝ ℝ) = 1 := by
    ext s; rw [D_apply]
    change fderiv ℝ (fun s : ℝ => s) s 1 = 1
    simp
  rw [this, mul_one, ofReal_const]

/-- The average in `θ`. -/
def av (F : SF (Pt 4) 𝕜) : SF (Pt 4) 𝕜 := kerOp 3 0 C.P (const ((C.P⁻¹ : ℝ) : 𝕜)) F

/-- The primitive in `θ`, with zero average, of `F - 𝖬F`. -/
def In (F : SF (Pt 4) 𝕜) : SF (Pt 4) 𝕜 := kerOp 3 0 C.P C.Kin F

variable {C} {F G : SF (Pt 4) 𝕜}

theorem av_add (F G : SF (Pt 4) 𝕜) : C.av (F + G) = C.av F + C.av G := kerOp_add _ _ _ _ _ _
theorem av_sub (F G : SF (Pt 4) 𝕜) : C.av (F - G) = C.av F - C.av G := kerOp_sub _ _ _ _ _ _
theorem av_neg (F : SF (Pt 4) 𝕜) : C.av (-F) = -C.av F := kerOp_neg _ _ _ _ _
theorem av_zero : C.av (0 : SF (Pt 4) 𝕜) = 0 := by have := av_sub (C := C) (0 : SF (Pt 4) 𝕜) 0; simpa using this
theorem av_const_mul (c : 𝕜) (F : SF (Pt 4) 𝕜) : C.av (const c * F) = const c * C.av F :=
  kerOp_const_mul _ _ _ _ _ _
theorem av_slow_mul {f : SF (Pt 4) 𝕜} (hf : Slow f) (F : SF (Pt 4) 𝕜) : C.av (f * F) = f * C.av F :=
  kerOp3_slow_mul hf _ _ _ _
theorem pd_av (i : Fin 4) (F : SF (Pt 4) 𝕜) : pd i (C.av F) = C.av (pd i F) := pd_kerOp _ _ _ _ _ _
theorem av_sum {ι : Type*} (s : Finset ι) (F : ι → SF (Pt 4) 𝕜) :
    C.av (∑ i ∈ s, F i) = ∑ i ∈ s, C.av (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using av_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, av_add, ih]

theorem In_add (F G : SF (Pt 4) 𝕜) : C.In (F + G) = C.In F + C.In G := kerOp_add _ _ _ _ _ _
theorem In_sub (F G : SF (Pt 4) 𝕜) : C.In (F - G) = C.In F - C.In G := kerOp_sub _ _ _ _ _ _
theorem In_neg (F : SF (Pt 4) 𝕜) : C.In (-F) = -C.In F := kerOp_neg _ _ _ _ _
theorem In_zero : C.In (0 : SF (Pt 4) 𝕜) = 0 := by have := In_sub (C := C) (0 : SF (Pt 4) 𝕜) 0; simpa using this
theorem In_const_mul (c : 𝕜) (F : SF (Pt 4) 𝕜) : C.In (const c * F) = const c * C.In F :=
  kerOp_const_mul _ _ _ _ _ _
theorem In_slow_mul {f : SF (Pt 4) 𝕜} (hf : Slow f) (F : SF (Pt 4) 𝕜) : C.In (f * F) = f * C.In F :=
  kerOp3_slow_mul hf _ _ _ _
theorem pd_In (i : Fin 4) (F : SF (Pt 4) 𝕜) : pd i (C.In F) = C.In (pd i F) := pd_kerOp _ _ _ _ _ _

theorem av_one : C.av (1 : SF (Pt 4) 𝕜) = 1 := by
  ext p
  rw [av, kerOp3_const_ker]
  have : (∫ s in (0 : ℝ)..C.P, (1 : SF (Pt 4) 𝕜) ![p 0, p 1, p 2, p 3 + s]) = ((C.P : ℝ) : 𝕜) := by
    change (∫ s in (0 : ℝ)..C.P, (1 : 𝕜)) = _
    rw [intervalIntegral.integral_const, sub_zero, RCLike.real_smul_eq_coe_mul, mul_one]
  rw [this, ← RCLike.ofReal_mul, inv_mul_cancel₀ C.P_pos.ne']
  simp

theorem In_one : C.In (1 : SF (Pt 4) 𝕜) = 0 := by
  ext p
  rw [In, kerOp3_apply]
  have h1 : (∫ s in (0 : ℝ)..C.P, (C.P⁻¹ * s - 1 / 2)) = 0 := by
    have e1 : IntervalIntegrable (fun s : ℝ => C.P⁻¹ * s) volume 0 C.P :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have e2 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 C.P :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub e1 e2, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
    have := C.P_pos.ne'
    simp only [smul_eq_mul]
    field_simp
    ring
  have h2 := (RCLike.ofRealCLM (K := 𝕜)).intervalIntegral_comp_comm (μ := volume) (a := 0) (b := C.P)
    (f := fun s => C.P⁻¹ * s - 1 / 2) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h1, map_zero] at h2
  refine Eq.trans (intervalIntegral.integral_congr fun s _ => ?_) h2
  change ((C.P⁻¹ * s - 1 / 2 : ℝ) : 𝕜) * 1 = _
  rw [mul_one]; rfl

theorem av_slow (h : Slow F) : C.av F = F := by
  have := av_slow_mul (C := C) h 1
  rwa [mul_one, av_one, mul_one] at this

theorem In_slow (h : Slow F) : C.In F = 0 := by
  have := In_slow_mul (C := C) h 1
  rwa [mul_one, In_one, mul_zero] at this

theorem _root_.MHD.PerT.av (h : PerT P F) : PerT P (C.av F) := h.kerOp _ _ _
theorem _root_.MHD.PerT.In (h : PerT P F) : PerT P (C.In F) := h.kerOp _ _ _

/-- The average of a derivative in `θ` vanishes. -/
theorem av_pd3 (h : PerT C.P F) : C.av (pd 3 F) = 0 := by
  ext p
  rw [av, kerOp3_pd3, (perT_iff.1 h) p]
  have : (kerOp 3 0 C.P (d1 (const ((C.P⁻¹ : ℝ) : 𝕜))) F) = 0 := by
    have e : d1 (const ((C.P⁻¹ : ℝ) : 𝕜) : SF ℝ 𝕜) = const 0 := by rw [d1, D_const, map_zero]
    rw [e]; ext q; rw [kerOp3_const_ker]; simp
  rw [this]
  simp only [add_zero, pt4_eta, const_apply, coe_zero, Pi.zero_apply]; ring

/-- The average is slow. -/
theorem slow_av (h : PerT C.P F) : Slow (C.av F) := by rw [Slow, pd_av, av_pd3 h]

/-- `∂_θ 𝖨F = F - 𝖬F`. -/
theorem pd3_In (h : PerT C.P F) : pd 3 (C.In F) = F - C.av F := by
  ext p
  rw [pd_In, In, kerOp3_pd3, (perT_iff.1 h) p, d1_Kin]
  change _ - C.av F p = F p - C.av F p
  rw [Kin_apply, Kin_apply, inv_mul_cancel₀ C.P_pos.ne', add_zero, pt4_eta, mul_zero, zero_sub]
  push_cast
  ring

/-- `𝖨F` has zero average. -/
theorem av_In (h : PerT C.P F) : C.av (C.In F) = 0 := by
  have h1 : C.In (pd 3 (C.In F)) = C.In F := by
    rw [pd3_In h, In_sub, In_slow (slow_av h), sub_zero]
  have h2 : C.In (pd 3 (C.In F)) = C.In F - C.av (C.In F) := by
    rw [← pd_In, pd3_In h.In]
  rw [h2] at h1
  exact sub_eq_self.1 h1

theorem In_pd3 (h : PerT C.P F) : C.In (pd 3 F) = F - C.av F := by rw [← pd_In, pd3_In h]

theorem In_sub_av (h : PerT C.P F) : C.In (F - C.av F) = C.In F := by
  rw [In_sub, In_slow (slow_av h), sub_zero]

theorem av_conj (F : SF (Pt 4) 𝕜) : C.av (SF.conj F) = SF.conj (C.av F) := by
  rw [av, av, conj_kerOp, conj_const, RCLike.conj_ofReal]

theorem In_conj (F : SF (Pt 4) 𝕜) : C.In (SF.conj F) = SF.conj (C.In F) := by
  rw [In, In, conj_kerOp]
  have : SF.conj (C.Kin : SF ℝ 𝕜) = C.Kin := by rw [Kin, conj_ofReal]
  rw [this]

theorem av_rfl4 (h : PerT C.P F) : C.av (rfl4 F) = rfl4 (C.av F) := kerOp3_rfl4 h fun _ => rfl

theorem In_rfl4 (h : PerT C.P F) : C.In (rfl4 F) = -rfl4 (C.In F) := by
  rw [In, kerOp3_rfl4 h (K' := -C.Kin), In, ← map_neg]
  · congr 1
    ext p
    have e : ∀ G : SF (Pt 4) 𝕜, (-G) p = -(G p) := fun _ => rfl
    rw [e, kerOp3_apply, kerOp3_apply, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => neg_mul _ _
  · intro s
    rw [coe_neg, Pi.neg_apply, Kin_apply, Kin_apply, ← RCLike.ofReal_neg]
    congr 1
    have := C.P_pos.ne'
    field_simp; ring

theorem av_shT (b : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) : C.av (shT b F) = shT b (C.av F) := kerOp3_shT _ _ _ _ _
theorem In_shT (b : SF ℝ ℝ) (F : SF (Pt 4) 𝕜) : C.In (shT b F) = shT b (C.In F) := kerOp3_shT _ _ _ _ _

end Config

/-! ### The size of `𝖬` and `𝖨` -/

section Classes

variable {k : ℕ} {s : ℕ} {J : Config k → Set ℝ} {ς : Weight k 4} {a : ℤ} {F : Fam k 4 𝕜}

/-- Weights that do not depend on `θ`. -/
def ThInd (ς : Weight k 4) : Prop := ∀ C p x, ς C (Function.update p 3 x) = ς C p

theorem ThInd.shift (h : ThInd ς) (C : Config k) (p : Pt 4) (s : ℝ) :
    ς C (p + s • Pi.single 3 (1 : ℝ)) = ς C p := by
  rw [add_e3, ← update_three, h]

theorem thInd_one : ThInd (one1 : Weight k 4) := fun _ _ _ => rfl

theorem fr4_shift {C : Config k} {p : Pt 4} (hp : p ∈ (fr4 J s).R C) (x : ℝ) :
    p + x • Pi.single 3 (1 : ℝ) ∈ (fr4 J s).R C := by
  rw [add_e3]; exact hp

/-- Kernels in `θ` for weights that do not depend on `θ`. -/
theorem IsO.kerTh {K : Config k → SF ℝ 𝕜} (h : IsO (fr4 J s) F (Wt a ς)) (hς : ThInd ς)
    (hK : ∃ N : ℕ, ∀ᶠ C in ev k, ∀ s ∈ Ioc 0 C.P, C.P * ‖K C s‖ ≤ C.L ^ N) :
    IsO (fr4 J s) (fun C => SF.kerOp 3 0 C.P (K C) (F C)) (Wt a ς) := by
  refine h.kerOp (Eventually.of_forall fun C p hp x => fr4_shift hp x) h.nonneg ?_
  obtain ⟨N, hN⟩ := hK
  refine ⟨N, ?_⟩
  filter_upwards [hN, h.nonneg] with C hC h0 p hp s hs
  rw [uIoc_of_le C.P_pos.le] at hs
  rw [sub_zero, abs_of_pos C.P_pos, Wt, hς.shift, Wt]
  exact mul_le_mul_of_nonneg_right (hC s hs) (h0 p hp)

theorem IsO.av (h : IsO (fr4 J s) F (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J s) (fun C => C.av (F C)) (Wt a ς) := by
  refine h.kerTh hς ⟨0, Eventually.of_forall fun C s _ => ?_⟩
  rw [const_apply, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 C.P_pos), mul_inv_cancel₀ C.P_pos.ne',
    pow_zero]

theorem IsO.In (h : IsO (fr4 J s) F (Wt a ς)) (hς : ThInd ς) :
    IsO (fr4 J s) (fun C => C.In (F C)) (Wt a ς) := by
  refine h.kerTh hς ⟨3, Eventually.of_forall fun C s hs => ?_⟩
  have hP := C.P_pos
  rw [Config.Kin_apply, RCLike.norm_ofReal]
  have h1 : 0 ≤ C.P⁻¹ * s := mul_nonneg (inv_pos.2 hP).le hs.1.le
  have h2 : C.P⁻¹ * s ≤ 1 := by rw [inv_mul_le_iff₀ hP, mul_one]; exact hs.2
  have h3 : |C.P⁻¹ * s - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hL := C.hL
  calc C.P * |C.P⁻¹ * s - 1 / 2| ≤ C.P * (1 / 2) := by gcongr
    _ = 4 * C.L := by rw [C.P_eq]; ring
    _ ≤ C.L ^ 3 := by nlinarith [mul_pos C.L_pos C.L_pos]

end Classes

end MHD
