/-
The algebra of smooth functions.

`SF E 𝕜` is the commutative algebra of `C^∞` functions on a real normed space `E` with values in
`𝕜 = ℝ` or `ℂ`, and `SF.D v` is the derivative in the direction of the constant vector `v`, as a
derivation of this algebra.  All the functions of the construction (stream functions, profiles,
coefficients) are elements of such algebras.  In this way the identities of Sections 2, 5 and 8 of the
paper are identities in commutative rings with derivations, and no smoothness side conditions appear.
-/
import Mathlib

open scoped ContDiff

noncomputable section

namespace MHD

/-- Smooth functions `E → 𝕜`. -/
structure SF (E : Type*) (𝕜 : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜] where
  toFun : E → 𝕜
  contDiff' : ContDiff ℝ ∞ toFun

namespace SF

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {𝕜 : Type*} [RCLike 𝕜]

instance : FunLike (SF E 𝕜) E 𝕜 where
  coe := SF.toFun
  coe_injective := fun f g h => by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : SF E 𝕜) : f.toFun = ⇑f := rfl

@[simp] theorem coe_mk (f : E → 𝕜) (hf : ContDiff ℝ ∞ f) : ⇑(SF.mk f hf) = f := rfl

@[ext] theorem ext {f g : SF E 𝕜} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem contDiff (f : SF E 𝕜) : ContDiff ℝ ∞ (⇑f) := f.contDiff'

@[fun_prop] theorem contDiff_n (f : SF E 𝕜) (n : ℕ∞) : ContDiff ℝ n (⇑f) := f.contDiff.of_le (by exact_mod_cast le_top)

@[fun_prop] theorem continuous (f : SF E 𝕜) : Continuous (⇑f) := f.contDiff.continuous

@[fun_prop] theorem differentiable (f : SF E 𝕜) : Differentiable ℝ (⇑f) :=
  f.contDiff.differentiable (by simp)

theorem differentiableAt (f : SF E 𝕜) (x : E) : DifferentiableAt ℝ (⇑f) x := f.differentiable x

instance : Zero (SF E 𝕜) := ⟨⟨fun _ => 0, contDiff_const⟩⟩
instance : One (SF E 𝕜) := ⟨⟨fun _ => 1, contDiff_const⟩⟩
instance : Add (SF E 𝕜) := ⟨fun f g => ⟨fun x => f x + g x, f.contDiff.add g.contDiff⟩⟩
instance : Neg (SF E 𝕜) := ⟨fun f => ⟨fun x => - f x, f.contDiff.neg⟩⟩
instance : Sub (SF E 𝕜) := ⟨fun f g => ⟨fun x => f x - g x, f.contDiff.sub g.contDiff⟩⟩
instance : Mul (SF E 𝕜) := ⟨fun f g => ⟨fun x => f x * g x, f.contDiff.mul g.contDiff⟩⟩
instance : SMul 𝕜 (SF E 𝕜) := ⟨fun c f => ⟨fun x => c * f x, contDiff_const.mul f.contDiff⟩⟩
instance : SMul ℕ (SF E 𝕜) := ⟨fun n f => ⟨fun x => n • f x, by
  simpa only [nsmul_eq_mul] using contDiff_const.mul f.contDiff⟩⟩
instance : SMul ℤ (SF E 𝕜) := ⟨fun n f => ⟨fun x => n • f x, by
  simpa only [zsmul_eq_mul] using contDiff_const.mul f.contDiff⟩⟩
instance : Pow (SF E 𝕜) ℕ := ⟨fun f n => ⟨fun x => f x ^ n, f.contDiff.pow n⟩⟩
instance : NatCast (SF E 𝕜) := ⟨fun n => ⟨fun _ => (n : 𝕜), contDiff_const⟩⟩
instance : IntCast (SF E 𝕜) := ⟨fun n => ⟨fun _ => (n : 𝕜), contDiff_const⟩⟩

@[simp] theorem coe_zero : ⇑(0 : SF E 𝕜) = 0 := rfl
@[simp] theorem coe_one : ⇑(1 : SF E 𝕜) = 1 := rfl
@[simp] theorem coe_add (f g : SF E 𝕜) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : SF E 𝕜) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : SF E 𝕜) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_mul (f g : SF E 𝕜) : ⇑(f * g) = ⇑f * ⇑g := rfl
@[simp] theorem coe_smul (c : 𝕜) (f : SF E 𝕜) : ⇑(c • f) = c • ⇑f := rfl
@[simp] theorem coe_pow (f : SF E 𝕜) (n : ℕ) : ⇑(f ^ n) = ⇑f ^ n := rfl
@[simp] theorem coe_natCast (n : ℕ) : ⇑(n : SF E 𝕜) = (n : E → 𝕜) := rfl
@[simp] theorem coe_intCast (n : ℤ) : ⇑(n : SF E 𝕜) = (n : E → 𝕜) := rfl

instance instCommRing : CommRing (SF E 𝕜) :=
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The constant function with value `c`. -/
def const : 𝕜 →+* SF E 𝕜 where
  toFun c := ⟨fun _ => c, contDiff_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem const_apply (c : 𝕜) (x : E) : (const c : SF E 𝕜) x = c := rfl

instance instAlgebra : Algebra 𝕜 (SF E 𝕜) where
  algebraMap := const
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

theorem algebraMap_eq (c : 𝕜) : algebraMap 𝕜 (SF E 𝕜) c = const c := rfl

theorem smul_eq_const_mul (c : 𝕜) (f : SF E 𝕜) : c • f = const c * f := rfl

/-- Evaluation at a point, as a ring homomorphism. -/
def evalHom (x : E) : SF E 𝕜 →+* 𝕜 where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evalHom_apply (x : E) (f : SF E 𝕜) : evalHom x f = f x := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SF E 𝕜) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (evalHom x) f s

@[simp] theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → SF E 𝕜) (x : E) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (evalHom x) f s

/-- The derivative in the direction of the constant vector `v`, as a derivation of `SF E 𝕜`. -/
def D (v : E) : Derivation 𝕜 (SF E 𝕜) (SF E 𝕜) where
  toFun f := ⟨fun x => fderiv ℝ f x v,
    (f.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    ext x
    simp only [coe_mk, coe_add, Pi.add_apply]
    rw [fderiv_add (f.differentiableAt x) (g.differentiableAt x)]; rfl
  map_smul' c f := by
    ext x
    simp only [coe_mk, coe_smul, Pi.smul_apply, RingHom.id_apply]
    rw [fderiv_const_smul (f.differentiableAt x) c]; rfl
  map_one_eq_zero' := by
    ext x
    change fderiv ℝ (fun _ : E => (1 : 𝕜)) x v = 0
    simp
  leibniz' f g := by
    ext x
    change fderiv ℝ (⇑f * ⇑g) x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v
    rw [fderiv_mul (f.differentiableAt x) (g.differentiableAt x)]
    simp

theorem D_apply (v : E) (f : SF E 𝕜) (x : E) : D v f x = fderiv ℝ f x v := rfl

@[simp] theorem D_const (v : E) (c : 𝕜) : D v (const c) = 0 := (D v).map_algebraMap c

@[simp] theorem D_mul (v : E) (f g : SF E 𝕜) : D v (f * g) = f * D v g + g * D v f :=
  (D v).leibniz f g

@[simp] theorem D_one (v : E) : D v (1 : SF E 𝕜) = 0 := (D v).map_one_eq_zero

theorem D_pow (v : E) (f : SF E 𝕜) (n : ℕ) : D v (f ^ n) = n • (f ^ (n - 1) * D v f) := by
  rw [Derivation.leibniz_pow]; rfl

theorem D_add_dir (v w : E) (f : SF E 𝕜) : D (v + w) f = D v f + D w f := by
  ext x; simp [D_apply]

theorem D_smul_dir (c : ℝ) (v : E) (f : SF E 𝕜) : D (c • v) f = const (c : 𝕜) * D v f := by
  ext x; simp [D_apply, RCLike.real_smul_eq_coe_mul]

@[simp] theorem D_zero_dir (f : SF E 𝕜) : D (0 : E) f = 0 := by
  ext x; simp [D_apply]

/-- Derivatives in constant directions commute. -/
theorem D_comm (v w : E) (f : SF E 𝕜) : D v (D w f) = D w (D v f) := by
  ext x
  have h1 : DifferentiableAt ℝ (fderiv ℝ (⇑f)) x :=
    ((f.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h2 : IsSymmSndFDerivAt ℝ (⇑f) x :=
    f.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)
  have e1 : ∀ a b : E, D a (D b f) x = fderiv ℝ (fderiv ℝ (⇑f)) x a b := by
    intro a b
    rw [D_apply]
    change fderiv ℝ (fun y => fderiv ℝ (⇑f) y b) x a = _
    rw [fderiv_clm_apply h1 (differentiableAt_const b)]
    simp
  rw [e1, e1]
  exact h2 v w

/-- Composition with a smooth map, as a ring homomorphism. -/
def comp (g : E' → E) (hg : ContDiff ℝ ∞ g) : SF E 𝕜 →+* SF E' 𝕜 where
  toFun f := ⟨fun x => f (g x), f.contDiff.comp hg⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem comp_apply (g : E' → E) (hg : ContDiff ℝ ∞ g) (f : SF E 𝕜) (x : E') :
    comp g hg f x = f (g x) := rfl

@[simp] theorem comp_const (g : E' → E) (hg : ContDiff ℝ ∞ g) (c : 𝕜) :
    comp g hg (const c) = const c := rfl

theorem comp_smul (g : E' → E) (hg : ContDiff ℝ ∞ g) (c : 𝕜) (f : SF E 𝕜) :
    comp g hg (c • f) = c • comp g hg f := rfl

theorem D_comp_apply (g : E' → E) (hg : ContDiff ℝ ∞ g) (f : SF E 𝕜) (v x : E') :
    D v (comp g hg f) x = fderiv ℝ f (g x) (fderiv ℝ g x v) := by
  rw [D_apply]
  change fderiv ℝ (⇑f ∘ g) x v = _
  rw [fderiv_comp x (f.differentiableAt _) (hg.differentiable (by simp) x)]
  rfl

/-- The inclusion of real functions, as a ring homomorphism. -/
def ofReal : SF E ℝ →+* SF E 𝕜 where
  toFun f := ⟨fun x => ((f x : ℝ) : 𝕜),
    ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff (n := ∞)).comp f.contDiff⟩
  map_one' := by ext x; exact RCLike.ofReal_one
  map_mul' f g := by ext x; exact RCLike.ofReal_mul (f x) (g x)
  map_zero' := by ext x; exact RCLike.ofReal_zero
  map_add' f g := by ext x; exact RCLike.ofReal_add (f x) (g x)

@[simp] theorem ofReal_apply (f : SF E ℝ) (x : E) : (ofReal f : SF E 𝕜) x = ((f x : ℝ) : 𝕜) := rfl

@[simp] theorem ofReal_const (c : ℝ) : (ofReal (const c) : SF E 𝕜) = const (c : 𝕜) := rfl

theorem ofReal_injective : Function.Injective (ofReal : SF E ℝ → SF E 𝕜) := by
  intro f g h
  ext x
  have := congrArg (fun F : SF E 𝕜 => F x) h
  simpa using this

@[simp] theorem D_ofReal (v : E) (f : SF E ℝ) : D v (ofReal f : SF E 𝕜) = ofReal (D v f) := by
  ext x
  rw [D_apply, ofReal_apply, D_apply]
  change fderiv ℝ ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘ ⇑f) x v = _
  rw [fderiv_comp x (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).differentiableAt (f.differentiableAt x),
    ContinuousLinearMap.fderiv]
  rfl

/-- Complex conjugation, as a ring homomorphism. -/
def conj : SF E 𝕜 →+* SF E 𝕜 where
  toFun f := ⟨fun x => starRingEnd 𝕜 (f x),
    ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).contDiff (n := ∞)).comp f.contDiff⟩
  map_one' := by ext x; exact map_one (starRingEnd 𝕜)
  map_mul' f g := by ext x; exact map_mul (starRingEnd 𝕜) (f x) (g x)
  map_zero' := by ext x; exact map_zero (starRingEnd 𝕜)
  map_add' f g := by ext x; exact map_add (starRingEnd 𝕜) (f x) (g x)

@[simp] theorem conj_apply (f : SF E 𝕜) (x : E) : conj f x = starRingEnd 𝕜 (f x) := rfl

@[simp] theorem conj_conj (f : SF E 𝕜) : conj (conj f) = f := by ext x; simp

@[simp] theorem conj_ofReal (f : SF E ℝ) : conj (ofReal f : SF E 𝕜) = ofReal f := by ext x; simp

@[simp] theorem conj_const (c : 𝕜) : conj (const c : SF E 𝕜) = const (starRingEnd 𝕜 c) := rfl

@[simp] theorem D_conj (v : E) (f : SF E 𝕜) : D v (conj f) = conj (D v f) := by
  ext x
  rw [D_apply, conj_apply, D_apply]
  change fderiv ℝ ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) ∘ ⇑f) x v = _
  rw [(RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).comp_fderiv]
  rfl

/-- The real part. -/
def re (f : SF E 𝕜) : SF E ℝ :=
  ⟨fun x => RCLike.re (f x), ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).contDiff (n := ∞)).comp f.contDiff⟩

@[simp] theorem re_apply (f : SF E 𝕜) (x : E) : re f x = RCLike.re (f x) := rfl

theorem ofReal_re_of_conj {f : SF E 𝕜} (h : conj f = f) : ofReal (re f) = f := by
  ext x
  have := congrArg (fun F : SF E 𝕜 => F x) h
  simp only [conj_apply] at this
  rw [ofReal_apply, re_apply]
  exact RCLike.conj_eq_iff_re.1 this

@[simp] theorem re_ofReal (f : SF E ℝ) : re (ofReal f : SF E 𝕜) = f := by ext x; simp

theorem re_add (f g : SF E 𝕜) : re (f + g) = re f + re g := by ext x; simp

theorem re_sub (f g : SF E 𝕜) : re (f - g) = re f - re g := by ext x; simp

@[simp] theorem D_re (v : E) (f : SF E 𝕜) : D v (re f) = re (D v f) := by
  ext x
  rw [D_apply, re_apply, D_apply]
  change fderiv ℝ ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ) ∘ ⇑f) x v = _
  rw [fderiv_comp x (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).differentiableAt (f.differentiableAt x),
    ContinuousLinearMap.fderiv]
  rfl

end SF

end MHD
