/-
Smooth functions of `n` real variables: partial derivatives, words of partial derivatives,
coordinates, substitutions and the chain rule.
-/
import Mhd.Calc.SF

open scoped ContDiff

noncomputable section

namespace MHD

/-- Points of `ℝⁿ`. -/
abbrev Pt (n : ℕ) := Fin n → ℝ

namespace SF

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- The partial derivative with respect to the variable number `i`. -/
def pd (i : Fin n) : Derivation 𝕜 (SF (Pt n) 𝕜) (SF (Pt n) 𝕜) := D (Pi.single i 1)

theorem pd_eq (i : Fin n) (F : SF (Pt n) 𝕜) : pd i F = D (Pi.single i 1) F := rfl

theorem pd_comm (i j : Fin n) (F : SF (Pt n) 𝕜) : pd i (pd j F) = pd j (pd i F) := D_comm _ _ _

@[simp] theorem pd_const (i : Fin n) (c : 𝕜) : pd i (const c) = 0 := D_const _ _

@[simp] theorem pd_mul (i : Fin n) (F G : SF (Pt n) 𝕜) : pd i (F * G) = F * pd i G + G * pd i F :=
  D_mul _ _ _

@[simp] theorem pd_one (i : Fin n) : pd i (1 : SF (Pt n) 𝕜) = 0 := D_one _

@[simp] theorem pd_ofReal (i : Fin n) (f : SF (Pt n) ℝ) :
    pd i (ofReal f : SF (Pt n) 𝕜) = ofReal (pd i f) := D_ofReal _ _

@[simp] theorem pd_conj (i : Fin n) (f : SF (Pt n) 𝕜) : pd i (conj f) = conj (pd i f) :=
  D_conj _ _

@[simp] theorem pd_re (i : Fin n) (f : SF (Pt n) 𝕜) : pd i (re f) = re (pd i f) := D_re _ _

/-- A directional derivative is a combination of partial derivatives. -/
theorem D_eq_sum (v : Pt n) (F : SF (Pt n) 𝕜) : D v F = ∑ i, const ((v i : ℝ) : 𝕜) * pd i F := by
  ext x
  rw [sum_apply]
  simp only [coe_mul, Pi.mul_apply, const_apply, pd_eq, D_apply]
  conv_lhs => rw [show v = ∑ i, v i • (Pi.single i (1 : ℝ) : Pt n) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, RCLike.real_smul_eq_coe_mul]

/-- The coordinate function number `i`. -/
def X (i : Fin n) : SF (Pt n) ℝ :=
  ⟨fun x => x i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff⟩

@[simp] theorem X_apply (i : Fin n) (x : Pt n) : X i x = x i := rfl

theorem D_X (v : Pt n) (i : Fin n) : D v (X i) = const (v i) := by
  ext x
  rw [D_apply, const_apply]
  change fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x v = v i
  rw [ContinuousLinearMap.fderiv]; rfl

theorem pd_X (i j : Fin n) : pd i (X j) = if j = i then 1 else 0 := by
  rw [pd_eq, D_X]
  split_ifs with h
  · subst h; rw [Pi.single_eq_same]; rfl
  · rw [Pi.single_eq_of_ne h]; rfl

@[simp] theorem pd_X_self (i : Fin n) : pd i (X i) = 1 := by rw [pd_X, ite_eq_left rfl]

theorem pd_X_ne {i j : Fin n} (h : j ≠ i) : pd i (X j) = 0 := by rw [pd_X, ite_eq_right h]

/-- Substitution: `subst g F` is the function `x ↦ F (g₀ x, …, g_{n-1} x)`. -/
def subst (g : Fin n → SF E ℝ) : SF (Pt n) 𝕜 →+* SF E 𝕜 :=
  comp (fun x i => g i x) (contDiff_pi.2 fun i => (g i).contDiff)

@[simp] theorem subst_apply (g : Fin n → SF E ℝ) (F : SF (Pt n) 𝕜) (x : E) :
    subst g F x = F (fun i => g i x) := rfl

@[simp] theorem subst_const (g : Fin n → SF E ℝ) (c : 𝕜) :
    subst g (const c : SF (Pt n) 𝕜) = const c := rfl

theorem subst_smul (g : Fin n → SF E ℝ) (c : 𝕜) (F : SF (Pt n) 𝕜) :
    subst g (c • F) = c • subst g F := rfl

@[simp] theorem subst_ofReal (g : Fin n → SF E ℝ) (F : SF (Pt n) ℝ) :
    subst g (ofReal F : SF (Pt n) 𝕜) = ofReal (subst g F) := rfl

@[simp] theorem subst_conj (g : Fin n → SF E ℝ) (F : SF (Pt n) 𝕜) :
    subst g (conj F) = conj (subst g F) := rfl

@[simp] theorem subst_X (g : Fin n → SF E ℝ) (i : Fin n) : subst g (X i) = g i := rfl

theorem subst_subst (g : Fin n → SF (Pt m) ℝ) (h : Fin m → SF E ℝ) (F : SF (Pt n) 𝕜) :
    subst h (subst g F) = subst (fun i => subst h (g i)) F := rfl

theorem subst_X_self (F : SF (Pt n) 𝕜) : subst (fun i => X i) F = F := rfl

/-- The chain rule. -/
theorem D_subst (g : Fin n → SF E ℝ) (F : SF (Pt n) 𝕜) (v : E) :
    D v (subst g F) = ∑ i, subst g (pd i F) * ofReal (D v (g i)) := by
  ext x
  rw [subst, D_comp_apply, sum_apply]
  have hd : fderiv ℝ (fun x i => g i x) x v = fun i => fderiv ℝ (⇑(g i)) x v := by
    rw [fderiv_pi fun i => (g i).differentiableAt x]
    rfl
  rw [hd]
  have h2 := congrArg (fun G : SF (Pt n) 𝕜 => G (fun i => g i x))
    (D_eq_sum (fun i => fderiv ℝ (⇑(g i)) x v) F)
  simp only [D_apply, sum_apply, coe_mul, Pi.mul_apply, const_apply] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_mul, Pi.mul_apply, comp_apply, ofReal_apply, D_apply, mul_comm]

theorem pd_subst (g : Fin n → SF (Pt m) ℝ) (F : SF (Pt n) 𝕜) (j : Fin m) :
    pd j (subst g F) = ∑ i, subst g (pd i F) * ofReal (pd j (g i)) := D_subst g F _

/-- The derivative of a function of one variable. -/
def d1 : Derivation 𝕜 (SF ℝ 𝕜) (SF ℝ 𝕜) := D (1 : ℝ)

theorem d1_apply (f : SF ℝ 𝕜) (x : ℝ) : d1 f x = deriv (⇑f) x := by
  change fderiv ℝ (⇑f) x 1 = _
  rw [fderiv_apply_one_eq_deriv]

theorem hasDerivAt (f : SF ℝ 𝕜) (x : ℝ) : HasDerivAt (⇑f) (d1 f x) x := by
  rw [d1_apply]; exact (f.differentiableAt x).hasDerivAt

/-- Composition `x ↦ f (g x)` with a function `f` of one variable. -/
def comp1 (g : SF E ℝ) : SF ℝ 𝕜 →+* SF E 𝕜 := comp (⇑g) g.contDiff

@[simp] theorem comp1_apply (g : SF E ℝ) (f : SF ℝ 𝕜) (x : E) : comp1 g f x = f (g x) := rfl

@[simp] theorem comp1_const (g : SF E ℝ) (c : 𝕜) : comp1 g (const c : SF ℝ 𝕜) = const c := rfl

@[simp] theorem comp1_ofReal (g : SF E ℝ) (f : SF ℝ ℝ) :
    comp1 g (ofReal f : SF ℝ 𝕜) = ofReal (comp1 g f) := rfl

@[simp] theorem comp1_conj (g : SF E ℝ) (f : SF ℝ 𝕜) : comp1 g (conj f) = conj (comp1 g f) := rfl

theorem D_comp1 (g : SF E ℝ) (f : SF ℝ 𝕜) (v : E) :
    D v (comp1 g f) = comp1 g (d1 f) * ofReal (D v g) := by
  ext x
  rw [comp1, D_comp_apply, coe_mul, Pi.mul_apply, comp_apply, ofReal_apply, D_apply]
  change fderiv ℝ (⇑f) (g x) (fderiv ℝ (⇑g) x v) = fderiv ℝ (⇑f) (g x) 1 * _
  conv_lhs => rw [show fderiv ℝ (⇑g) x v = (fderiv ℝ (⇑g) x v) • (1 : ℝ) by simp]
  rw [map_smul, RCLike.real_smul_eq_coe_mul, mul_comm]

/-- A function of the variable number `i` only. -/
def lift (i : Fin n) : SF ℝ 𝕜 →+* SF (Pt n) 𝕜 := comp1 (X i)

@[simp] theorem lift_apply (i : Fin n) (f : SF ℝ 𝕜) (x : Pt n) : lift i f x = f (x i) := rfl

@[simp] theorem lift_ofReal (i : Fin n) (f : SF ℝ ℝ) :
    (lift i (ofReal f) : SF (Pt n) 𝕜) = ofReal (lift i f) := rfl

@[simp] theorem lift_const (i : Fin n) (c : 𝕜) : (lift i (const c) : SF (Pt n) 𝕜) = const c := rfl

@[simp] theorem pd_lift_self (i : Fin n) (f : SF ℝ 𝕜) : pd i (lift i f) = lift i (d1 f) := by
  rw [lift, pd_eq, D_comp1, ← pd_eq, pd_X_self, map_one, mul_one]

theorem pd_lift_ne {i j : Fin n} (h : j ≠ i) (f : SF ℝ 𝕜) : pd i (lift j f) = 0 := by
  rw [lift, pd_eq, D_comp1, ← pd_eq, pd_X_ne h, map_zero, mul_zero]

/-! ### Words of partial derivatives -/

/-- The word `∂_{w₁} ∂_{w₂} ⋯ ∂_{w_s} F`. -/
def pdw (w : List (Fin n)) (F : SF (Pt n) 𝕜) : SF (Pt n) 𝕜 := w.foldr (fun i G => pd i G) F

@[simp] theorem pdw_nil (F : SF (Pt n) 𝕜) : pdw [] F = F := rfl

@[simp] theorem pdw_cons (i : Fin n) (w : List (Fin n)) (F : SF (Pt n) 𝕜) :
    pdw (i :: w) F = pd i (pdw w F) := rfl

theorem pdw_append (w w' : List (Fin n)) (F : SF (Pt n) 𝕜) :
    pdw (w ++ w') F = pdw w (pdw w' F) := by
  simp [pdw, List.foldr_append]

theorem pdw_singleton (i : Fin n) (F : SF (Pt n) 𝕜) : pdw [i] F = pd i F := rfl

theorem pdw_pd (w : List (Fin n)) (i : Fin n) (F : SF (Pt n) 𝕜) :
    pdw w (pd i F) = pd i (pdw w F) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [pdw_cons, ih, pdw_cons, pd_comm]

theorem pdw_perm {w w' : List (Fin n)} (h : w.Perm w') (F : SF (Pt n) 𝕜) : pdw w F = pdw w' F := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [pdw_cons, ih, pdw_cons]
  | swap i j l => simp only [pdw_cons]; rw [pd_comm]
  | trans _ _ h1 h2 => rw [h1, h2]

theorem pdw_comm (w w' : List (Fin n)) (F : SF (Pt n) 𝕜) :
    pdw w (pdw w' F) = pdw w' (pdw w F) := by
  rw [← pdw_append, ← pdw_append]
  exact pdw_perm List.perm_append_comm F

@[simp] theorem pdw_zero (w : List (Fin n)) : pdw w (0 : SF (Pt n) 𝕜) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, map_zero]

theorem pdw_add (w : List (Fin n)) (F G : SF (Pt n) 𝕜) : pdw w (F + G) = pdw w F + pdw w G := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, map_add, pdw_cons, pdw_cons]

theorem pdw_neg (w : List (Fin n)) (F : SF (Pt n) 𝕜) : pdw w (-F) = -pdw w F := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, map_neg, pdw_cons]

theorem pdw_sub (w : List (Fin n)) (F G : SF (Pt n) 𝕜) : pdw w (F - G) = pdw w F - pdw w G := by
  rw [sub_eq_add_neg, pdw_add, pdw_neg, ← sub_eq_add_neg]

theorem pdw_smul (w : List (Fin n)) (c : 𝕜) (F : SF (Pt n) 𝕜) : pdw w (c • F) = c • pdw w F := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, Derivation.map_smul, pdw_cons]

theorem pdw_const_mul (w : List (Fin n)) (c : 𝕜) (F : SF (Pt n) 𝕜) :
    pdw w (const c * F) = const c * pdw w F := pdw_smul w c F

theorem pdw_sum {ι : Type*} (s : Finset ι) (F : ι → SF (Pt n) 𝕜) (w : List (Fin n)) :
    pdw w (∑ i ∈ s, F i) = ∑ i ∈ s, pdw w (F i) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, map_sum]; rfl

theorem pdw_ofReal (w : List (Fin n)) (F : SF (Pt n) ℝ) :
    pdw w (ofReal F : SF (Pt n) 𝕜) = ofReal (pdw w F) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, pd_ofReal, pdw_cons]

theorem pdw_conj (w : List (Fin n)) (F : SF (Pt n) 𝕜) : pdw w (conj F) = conj (pdw w F) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, pd_conj, pdw_cons]

theorem pdw_const (w : List (Fin n)) (hw : w ≠ []) (c : 𝕜) : pdw w (const c) = 0 := by
  induction w with
  | nil => exact absurd rfl hw
  | cons i w ih =>
    rcases eq_or_ne w [] with h | h
    · subst h; simp
    · rw [pdw_cons, ih h, map_zero]

/-- Two smooth functions which agree near a point have the same derivatives there. -/
theorem D_congr_of_eventuallyEq {F G : SF E 𝕜} {x : E} (h : ⇑F =ᶠ[nhds x] ⇑G) (v : E) :
    ⇑(D v F) =ᶠ[nhds x] ⇑(D v G) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [D_apply, D_apply, hy.fderiv_eq]

theorem pdw_congr_of_eventuallyEq {F G : SF (Pt n) 𝕜} {x : Pt n} (h : ⇑F =ᶠ[nhds x] ⇑G)
    (w : List (Fin n)) : ⇑(pdw w F) =ᶠ[nhds x] ⇑(pdw w G) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact D_congr_of_eventuallyEq ih _

end SF

end MHD
