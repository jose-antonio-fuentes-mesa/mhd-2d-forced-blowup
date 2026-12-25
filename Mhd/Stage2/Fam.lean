/-
Section 8.2 of the paper: families `F = (F_{jℓ})` of profiles, as elements of the algebra of finite
formal sums `∑ F_{jℓ} ϱ^j e^{iℓϑ}`, which is the monoid algebra of `ℕ × ℤ` over the algebra of profiles.
-/
import Mhd.Stage2.Window

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The algebra of the families. -/
abbrev Fm := AddMonoidAlgebra Prof (ℕ × ℤ)

namespace Fm

/-- The component number `i = (j, ℓ)` of a family. -/
def co (X : Fm) (i : ℕ × ℤ) : Prof := X.coeff i

/-- The family with only one component. -/
abbrev sg (i : ℕ × ℤ) (F : Prof) : Fm := AddMonoidAlgebra.single i F

theorem ext_co {X Y : Fm} (h : ∀ i, X.co i = Y.co i) : X = Y := by
  apply AddMonoidAlgebra.coeff_injective
  ext1 i
  exact h i

@[simp] theorem co_zero (i : ℕ × ℤ) : co 0 i = 0 := rfl
@[simp] theorem co_add (X Y : Fm) (i : ℕ × ℤ) : co (X + Y) i = co X i + co Y i := rfl
@[simp] theorem co_neg (X : Fm) (i : ℕ × ℤ) : co (-X) i = -co X i := rfl
@[simp] theorem co_sub (X Y : Fm) (i : ℕ × ℤ) : co (X - Y) i = co X i - co Y i := rfl

theorem co_sg (i j : ℕ × ℤ) (F : Prof) : co (sg i F) j = if i = j then F else 0 := by
  classical
  rw [co, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem co_sg_self (i : ℕ × ℤ) (F : Prof) : co (sg i F) i = F := by rw [co_sg, ite_eq_left rfl]
theorem co_sg_ne {i j : ℕ × ℤ} (h : i ≠ j) (F : Prof) : co (sg i F) j = 0 := by rw [co_sg, ite_eq_right h]

theorem co_sum {ι : Type*} (s : Finset ι) (X : ι → Fm) (i : ℕ × ℤ) :
    co (∑ a ∈ s, X a) i = ∑ a ∈ s, co (X a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, co_add, ih]

/-- The support of the family is contained in `s`. -/
def Sup (s : Finset (ℕ × ℤ)) (X : Fm) : Prop := ∀ i ∉ s, co X i = 0

theorem Sup.add {s : Finset (ℕ × ℤ)} {X Y : Fm} (h : Sup s X) (h' : Sup s Y) : Sup s (X + Y) :=
  fun i hi => by rw [co_add, h i hi, h' i hi, add_zero]
theorem Sup.mono {s s' : Finset (ℕ × ℤ)} {X : Fm} (h : Sup s X) (hs : s ⊆ s') : Sup s' X :=
  fun i hi => h i fun h' => hi (hs h')

/-- A family is the sum of its components. -/
theorem eq_sum {s : Finset (ℕ × ℤ)} {X : Fm} (h : Sup s X) : X = ∑ i ∈ s, sg i (co X i) := by
  classical
  refine ext_co fun j => ?_
  rw [co_sum]
  simp only [co_sg]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact h j hj

/-- **The product of families** is the convolution of the components. -/
theorem co_mul {s s' : Finset (ℕ × ℤ)} {X Y : Fm} (hX : Sup s X) (hY : Sup s' Y) (m : ℕ × ℤ) :
    co (X * Y) m = ∑ p ∈ s ×ˢ s', if p.1 + p.2 = m then co X p.1 * co Y p.2 else 0 := by
  conv_lhs => rw [eq_sum hX, eq_sum hY, Finset.sum_mul_sum]
  rw [co_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [co_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, co_sg]

/-- Functions as families with one component `(0, 0)`. -/
def io : Prof →+* Fm := AddMonoidAlgebra.singleZeroRingHom

theorem io_apply (f : Prof) : io f = sg 0 f := rfl

theorem co_io_mul (f : Prof) (X : Fm) (i : ℕ × ℤ) : co (io f * X) i = f * co X i := by
  classical
  have h1 : Sup {0} (io f) := fun j hj => co_sg_ne (Ne.symm (by simpa using hj)) f
  have h2 : Sup X.coeff.support X := fun j hj => Finsupp.notMem_support_iff.1 hj
  rw [co_mul h1 h2, Finset.sum_product, Finset.sum_singleton]
  simp only [zero_add]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rw [io_apply, co_sg_self]
  · rw [h2 i hi, mul_zero]

/-! ### Operators acting on the components -/

/-- The operator that acts on the component `i` as `T i`. -/
def cmap (T : ℕ × ℤ → Prof → Prof) (h0 : ∀ i, T i 0 = 0) (X : Fm) : Fm :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset X.coeff.support (fun i => T i (co X i)) fun i hi => by
    rw [Finsupp.mem_support_iff]
    intro h
    exact hi (by rw [co, h, h0]))

theorem co_cmap (T : ℕ × ℤ → Prof → Prof) (h0 : ∀ i, T i 0 = 0) (X : Fm) (i : ℕ × ℤ) :
    co (cmap T h0 X) i = T i (co X i) := rfl

theorem Sup.cmap {s : Finset (ℕ × ℤ)} {X : Fm} (h : Sup s X) {T : ℕ × ℤ → Prof → Prof}
    (h0 : ∀ i, T i 0 = 0) : Sup s (cmap T h0 X) := fun i hi => by rw [co_cmap, h i hi, h0]

theorem cmap_sg (T : ℕ × ℤ → Prof → Prof) (h0 : ∀ i, T i 0 = 0) (i : ℕ × ℤ) (F : Prof) :
    cmap T h0 (sg i F) = sg i (T i F) := by
  refine ext_co fun j => ?_
  rw [co_cmap, co_sg, co_sg]
  split_ifs with h
  · rw [h]
  · exact h0 j

/-- Operators which are derivations, with a shift of the index. -/
def der (T : ℕ × ℤ → Prof → Prof) (h0 : ∀ i, T i 0 = 0) (hadd : ∀ i F G, T i (F + G) = T i F + T i G)
    (hl : ∀ i j F G, T (i + j) (F * G) = F * T j G + G * T i F) : Derivation ℤ Fm Fm :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := cmap T h0
      map_zero' := ext_co fun i => by rw [co_cmap, co_zero, h0]
      map_add' := fun X Y => ext_co fun i => by rw [co_cmap, co_add, co_add, hadd, co_cmap, co_cmap] }) (by
    have hA : ∀ X Y, cmap T h0 (X + Y) = cmap T h0 X + cmap T h0 Y := fun X Y => ext_co fun i => by
      rw [co_cmap, co_add, co_add, hadd, co_cmap, co_cmap]
    have hZ : cmap T h0 0 = 0 := ext_co fun i => by rw [co_cmap, co_zero, h0]
    intro X Y
    change cmap T h0 (X * Y) = X * cmap T h0 Y + Y * cmap T h0 X
    induction X using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, zero_mul, hZ, mul_zero, add_zero]
    | add X X' hX hX' => rw [add_mul, hA, hA, hX, hX']; ring
    | single i F =>
      induction Y using AddMonoidAlgebra.induction_linear with
      | zero => rw [mul_zero, hZ, mul_zero, zero_mul, add_zero]
      | add Y Y' hY hY' => rw [mul_add, hA, hA, hY, hY']; ring
      | single j G =>
        change cmap T h0 (sg i F * sg j G) = sg i F * cmap T h0 (sg j G) + sg j G * cmap T h0 (sg i F)
        rw [AddMonoidAlgebra.single_mul_single, cmap_sg, cmap_sg, cmap_sg, hl,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_comm j i,
          ← AddMonoidAlgebra.single_add])

theorem co_der {T : ℕ × ℤ → Prof → Prof} {h0 : ∀ i, T i 0 = 0} {hadd : ∀ i F G, T i (F + G) = T i F + T i G}
    {hl : ∀ i j F G, T (i + j) (F * G) = F * T j G + G * T i F} (X : Fm) (i : ℕ × ℤ) :
    co (der T h0 hadd hl X) i = T i (co X i) := rfl

theorem Sup.der {s : Finset (ℕ × ℤ)} {X : Fm} (h : Sup s X) {T : ℕ × ℤ → Prof → Prof}
    {h0 : ∀ i, T i 0 = 0} {hadd : ∀ i F G, T i (F + G) = T i F + T i G}
    {hl : ∀ i j F G, T (i + j) (F * G) = F * T j G + G * T i F} : Sup s (der T h0 hadd hl X) :=
  fun i hi => by rw [co_der, h i hi, h0]

end Fm

/-! ### The operators (8.5) -/

namespace Config

variable {k : ℕ} (C : Config k)

/-- The wavenumber `κ₀`. -/
def k0 : ℝ := kap0 C.μ
/-- The growth rate `h = μκ₀`. -/
def hr : ℝ := C.μ * C.k0

theorem k0_pos : 0 < C.k0 := kap0_pos _
theorem hr_pos : 0 < C.hr := mul_pos C.μ_pos C.k0_pos

/-- The operator `d_a^ℓ F = d_a F + iℓκ₀ p_a F`. -/
def dl (ℓ : ℤ) (c : Fin 2) (F : Prof) : Prof :=
  C.dd c F + const (Complex.I * ℓ * ((C.k0 : ℝ) : ℂ)) * rc (C.pa c) * F

theorem dl_zero_fn (ℓ : ℤ) (c : Fin 2) : C.dl ℓ c 0 = 0 := by rw [dl, map_zero, mul_zero, add_zero]
theorem dl_add (ℓ : ℤ) (c : Fin 2) (F G : Prof) : C.dl ℓ c (F + G) = C.dl ℓ c F + C.dl ℓ c G := by
  simp only [dl, map_add]; ring
theorem dl_mul (ℓ ℓ' : ℤ) (c : Fin 2) (F G : Prof) :
    C.dl (ℓ + ℓ') c (F * G) = F * C.dl ℓ' c G + G * C.dl ℓ c F := by
  have e : (const (Complex.I * ((ℓ + ℓ' : ℤ) : ℂ) * ((C.k0 : ℝ) : ℂ)) : Prof) =
      const (Complex.I * ℓ * ((C.k0 : ℝ) : ℂ)) + const (Complex.I * ℓ' * ((C.k0 : ℝ) : ℂ)) := by
    rw [← map_add]; congr 1; push_cast; ring
  simp only [dl, e, Derivation.leibniz, smul_eq_mul]; ring
theorem dl_wave0 (c : Fin 2) (F : Prof) : C.dl 0 c F = C.dd c F := by rw [dl]; simp

/-- The operator `𝓣_{jℓ} F = 𝓣F + (jhΓ + iℓκ₀νe₂) F`. -/
def trl (i : ℕ × ℤ) (F : Prof) : Prof :=
  C.tr F + (const (((i.1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) +
    const (Complex.I * i.2 * ((C.k0 : ℝ) : ℂ)) * rc (const C.ν * C.ee 1)) * F

theorem trl_zero_fn (i : ℕ × ℤ) : C.trl i 0 = 0 := by rw [trl, map_zero, mul_zero, add_zero]
theorem trl_add (i : ℕ × ℤ) (F G : Prof) : C.trl i (F + G) = C.trl i F + C.trl i G := by
  simp only [trl, map_add]; ring
theorem trl_mul (i i' : ℕ × ℤ) (F G : Prof) :
    C.trl (i + i') (F * G) = F * C.trl i' G + G * C.trl i F := by
  have e : (const (Complex.I * (((i + i').2 : ℤ) : ℂ) * ((C.k0 : ℝ) : ℂ)) : Prof) =
      const (Complex.I * i.2 * ((C.k0 : ℝ) : ℂ)) + const (Complex.I * i'.2 * ((C.k0 : ℝ) : ℂ)) := by
    rw [← map_add, Prod.snd_add]; congr 1; push_cast; ring
  have e' : (const ((((i + i').1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) : Prof) =
      const (((i.1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) + const (((i'.1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) := by
    rw [← map_add, Prod.fst_add]; congr 1; push_cast; ring
  simp only [trl, e, e', Derivation.leibniz, smul_eq_mul]; ring
theorem trl_00 (F : Prof) : C.trl 0 F = C.tr F := by rw [trl]; simp

/-- `d_a` acting on families. -/
def Dd (c : Fin 2) : Derivation ℤ Fm Fm :=
  Fm.der (fun i => C.dl i.2 c) (fun _ => C.dl_zero_fn _ _) (fun _ => C.dl_add _ _)
    fun _ _ => C.dl_mul _ _ _
/-- `𝓣` acting on families. -/
def Tr : Derivation ℤ Fm Fm :=
  Fm.der (fun i => C.trl i) (fun _ => C.trl_zero_fn _) (fun _ => C.trl_add _) fun _ _ => C.trl_mul _ _

theorem co_Dd (c : Fin 2) (X : Fm) (i : ℕ × ℤ) : (C.Dd c X).co i = C.dl i.2 c (X.co i) := rfl
theorem co_Tr (X : Fm) (i : ℕ × ℤ) : (C.Tr X).co i = C.trl i (X.co i) := rfl

/-- The coefficients `d₁p₂ = d₂p₁`. -/
theorem dd_pa : C.dd 0 (rc (C.pa 1)) = C.dd 1 (rc (C.pa 0)) := by
  rw [dd_slow (C.slow_pa 1), dd_slow (C.slow_pa 0), pd_ofReal, pd_ofReal, C.pd_pa 1 0]

theorem dl_comm (ℓ : ℤ) (F : Prof) : C.dl ℓ 0 (C.dl ℓ 1 F) = C.dl ℓ 1 (C.dl ℓ 0 F) := by
  have h1 := C.dd_comm F
  have h2 := C.dd_pa
  have hc : ∀ (c : Fin 2) (a : ℂ), C.dd c (const a) = 0 := fun c a => by
    rw [dd_eq, pd_const, pd_const]; ring
  simp only [dl, map_add, Derivation.leibniz, smul_eq_mul, hc]
  linear_combination h1 + const (Complex.I * ℓ * ((C.k0 : ℝ) : ℂ)) * F * h2

theorem Dd_comm (X : Fm) : C.Dd 0 (C.Dd 1 X) = C.Dd 1 (C.Dd 0 X) :=
  Fm.ext_co fun i => by rw [co_Dd, co_Dd, co_Dd, co_Dd, dl_comm]

/-- The bracket of families, (8.5). -/
def BrF (X Y : Fm) : Fm := brD (C.Dd 0) (C.Dd 1) X Y
/-- The Laplacian of families, (8.5). -/
def LF (X : Fm) : Fm :=
  lapD (C.Dd 0) (C.Dd 1) (Fm.io (rc (C.gm 0 0))) (Fm.io (rc (C.gm 0 1))) (Fm.io (rc (C.gm 1 1))) X

theorem BrF_eq (X Y : Fm) : C.BrF X Y = C.Dd 0 X * C.Dd 1 Y - C.Dd 1 X * C.Dd 0 Y := rfl

/-- The operator `𝓛^ℓ F = G^{ab} d_a^ℓ d_b^ℓ F`. -/
def lpl (ℓ : ℤ) (F : Prof) : Prof := rc (C.gm 0 0) * C.dl ℓ 0 (C.dl ℓ 0 F) +
  2 * rc (C.gm 0 1) * C.dl ℓ 0 (C.dl ℓ 1 F) + rc (C.gm 1 1) * C.dl ℓ 1 (C.dl ℓ 1 F)

theorem co_LF (X : Fm) (i : ℕ × ℤ) : (C.LF X).co i = C.lpl i.2 (X.co i) := by
  have two : (2 : Fm) = Fm.io 2 := (map_ofNat Fm.io 2).symm
  rw [LF, lapD, two, ← map_mul, Fm.co_add, Fm.co_add, Fm.co_io_mul, Fm.co_io_mul, Fm.co_io_mul]
  rfl

theorem lpl_wave0 (F : Prof) : C.lpl 0 F = C.lp F := by simp only [lpl, dl_wave0]; rfl

theorem BrF_add_left (X X' Y : Fm) : C.BrF (X + X') Y = C.BrF X Y + C.BrF X' Y := by
  simp only [BrF_eq, map_add]; ring
theorem BrF_add_right (X Y Y' : Fm) : C.BrF X (Y + Y') = C.BrF X Y + C.BrF X Y' := by
  simp only [BrF_eq, map_add]; ring
theorem LF_add (X Y : Fm) : C.LF (X + Y) = C.LF X + C.LF Y := by
  simp only [LF, lapD, map_add]; ring

theorem Sup_Dd {s : Finset (ℕ × ℤ)} {X : Fm} (h : Fm.Sup s X) (c : Fin 2) : Fm.Sup s (C.Dd c X) := h.der
theorem Sup_LF {s : Finset (ℕ × ℤ)} {X : Fm} (h : Fm.Sup s X) : Fm.Sup s (C.LF X) := fun i hi => by
  rw [co_LF, h i hi, lpl]
  simp only [dl_zero_fn, mul_zero, add_zero]

/-- **The components of a bracket.** -/
theorem co_BrF {s s' : Finset (ℕ × ℤ)} {X Y : Fm} (hX : Fm.Sup s X) (hY : Fm.Sup s' Y) (m : ℕ × ℤ) :
    (C.BrF X Y).co m = ∑ p ∈ s ×ˢ s', if p.1 + p.2 = m then
      C.dl p.1.2 0 (X.co p.1) * C.dl p.2.2 1 (Y.co p.2) - C.dl p.1.2 1 (X.co p.1) * C.dl p.2.2 0 (Y.co p.2)
      else 0 := by
  rw [BrF_eq, Fm.co_sub, Fm.co_mul (C.Sup_Dd hX 0) (C.Sup_Dd hY 1), Fm.co_mul (C.Sup_Dd hX 1) (C.Sup_Dd hY 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rfl
  · exact sub_zero 0

/-! ### Averages of the components with `ℓ = 0`: (8.7) -/

variable {C}

/-- The components of the family are periodic. -/
def PerF (P : ℝ) (X : Fm) : Prop := ∀ i, PerT P (X.co i)

theorem _root_.MHD.PerT.dl {P : ℝ} {F : Prof} (h : PerT P F) (ℓ : ℤ) (c : Fin 2) : PerT P (C.dl ℓ c F) :=
  (h.dd c).add (((Slow.const _).mul (C.slow_pa c)).perT.mul h)

theorem PerF.Dd {P : ℝ} {X : Fm} (h : PerF P X) (c : Fin 2) : PerF P (C.Dd c X) := fun i => (h i).dl _ _

theorem PerF.mul {P : ℝ} {X Y : Fm} (h : PerF P X) (h' : PerF P Y) : PerF P (X * Y) := fun m => by
  have h1 : Fm.Sup X.coeff.support X := fun j hj => Finsupp.notMem_support_iff.1 hj
  have h2 : Fm.Sup Y.coeff.support Y := fun j hj => Finsupp.notMem_support_iff.1 hj
  rw [Fm.co_mul h1 h2]
  refine PerT.sum fun p _ => ?_
  split_ifs
  · exact (h _).mul (h' _)
  · exact PerT.zero

theorem PerF.add {P : ℝ} {X Y : Fm} (h : PerF P X) (h' : PerF P Y) : PerF P (X + Y) :=
  fun i => (h i).add (h' i)

/-- (8.7), first part. -/
theorem av_co_BrF {X Y : Fm} (hX : PerF C.P X) (hY : PerF C.P Y) (j : ℕ) :
    C.av ((C.BrF X Y).co (j, 0)) = const ((C.ν⁻¹ : ℝ) : ℂ) *
      (pd 2 (C.av ((C.Dd 0 X * Y).co (j, 0))) - pd 1 (C.av ((C.Dd 1 X * Y).co (j, 0)))) := by
  have h1 := ((hX.Dd (C := C) 0).mul hY) (j, 0)
  have h2 := ((hX.Dd (C := C) 1).mul hY) (j, 0)
  rw [BrF, brD_eq_div C.Dd_comm, Fm.co_sub, co_Dd, co_Dd, dl_wave0, dl_wave0, av_sub, av_dd h1, av_dd h2]
  change const _ * pd 2 _ - const _ * pd 1 _ = _
  ring

variable (C) in
/-- The quadratic expressions `𝒬^{bi}` for families. -/
def QF (c i : Fin 2) (X Y : Fm) : Fm :=
  quadD (C.Dd c) (C.Dd 0) (C.Dd 1) (Fm.io (rc (C.gm i 0))) (Fm.io (rc (C.gm i 1))) X Y

theorem Dd_io_gm (c a b : Fin 2) : C.Dd c (Fm.io (rc (C.gm a b))) = 0 := by
  refine Fm.ext_co fun i => ?_
  rw [co_Dd, Fm.io_apply, Fm.co_sg, Fm.co_zero]
  split_ifs with h
  · rw [← h]
    change C.dl 0 c _ = 0
    rw [dl_wave0, dd_gm]
  · exact C.dl_zero_fn _ _

/-- (8.7), second part. -/
theorem av_co_BrF_LF {X Y : Fm} (hX : PerF C.P X) (hY : PerF C.P Y) (j : ℕ) :
    C.av ((C.BrF X (C.LF Y) + C.BrF Y (C.LF X)).co (j, 0)) = const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 *
      (pd 2 (pd 1 (C.av ((C.QF 0 0 X Y).co (j, 0)))) + pd 2 (pd 2 (C.av ((C.QF 0 1 X Y).co (j, 0)))) -
        pd 1 (pd 1 (C.av ((C.QF 1 0 X Y).co (j, 0)))) - pd 1 (pd 2 (C.av ((C.QF 1 1 X Y).co (j, 0))))) := by
  have hio : ∀ f : Prof, Slow f → PerF C.P (Fm.io f) := fun f hf i => by
    rw [Fm.io_apply, Fm.co_sg]
    split_ifs
    · exact hf.perT
    · exact PerT.zero
  have hQ : ∀ c i, PerF C.P (C.QF c i X Y) := by
    intro c i
    exact ((hio _ (slow_gm i 0)).mul (((hX.Dd c).mul (hY.Dd 0)).add ((hY.Dd c).mul (hX.Dd 0)))).add
      ((hio _ (slow_gm i 1)).mul (((hX.Dd c).mul (hY.Dd 1)).add ((hY.Dd c).mul (hX.Dd 1))))
  have h := brD_lapD_eq (d₁ := C.Dd 0) (d₂ := C.Dd 1) (g₁₁ := Fm.io (rc (C.gm 0 0)))
    (g₁₂ := Fm.io (rc (C.gm 0 1))) (g₂₂ := Fm.io (rc (C.gm 1 1))) C.Dd_comm (Dd_io_gm 0 0 0)
    (Dd_io_gm 1 0 0) (Dd_io_gm 0 0 1) (Dd_io_gm 1 0 1) (Dd_io_gm 0 1 1) (Dd_io_gm 1 1 1) X Y
  have h' : C.BrF X (C.LF Y) + C.BrF Y (C.LF X) = C.Dd 1 (C.Dd 0 (C.QF 0 0 X Y)) +
      C.Dd 1 (C.Dd 1 (C.QF 0 1 X Y)) - C.Dd 0 (C.Dd 0 (C.QF 1 0 X Y)) -
      C.Dd 0 (C.Dd 1 (C.QF 1 1 X Y)) := by
    have e : C.gm 1 0 = C.gm 0 1 := gm_comm 1 0
    simp only [QF, e]
    exact h
  have e : ∀ (G : Fm), PerF C.P G → ∀ c c', C.av ((C.Dd c (C.Dd c' G)).co (j, 0)) =
      const ((C.ν⁻¹ : ℝ) : ℂ) ^ 2 * pd (zi c) (pd (zi c') (C.av (G.co (j, 0)))) := by
    intro G hG c c'
    rw [co_Dd, co_Dd, dl_wave0, dl_wave0, av_dd ((hG _).dd c'), av_dd (hG _)]
    simp only [pd_mul, pd_const, mul_zero, add_zero]
    ring
  rw [h', Fm.co_sub, Fm.co_sub, Fm.co_add, av_sub, av_sub, av_add, e _ (hQ 0 0), e _ (hQ 0 1),
    e _ (hQ 1 0), e _ (hQ 1 1)]
  change const _ ^ 2 * pd 2 (pd 1 _) + const _ ^ 2 * pd 2 (pd 2 _) - const _ ^ 2 * pd 1 (pd 1 _) -
    const _ ^ 2 * pd 1 (pd 2 _) = _
  ring

end Config

end MHD
