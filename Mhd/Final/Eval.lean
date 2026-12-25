/-
Section 8.2 of the paper: the function `∑ (ηϱ)^j e^{iℓϑ} F_{jℓ}` represented by a family, and Lemma 8.2.
-/
import Mhd.Stage2.Main

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-- The phase along the layer, `ϑ = νκ₀Y₂`. -/
def vth : SF (Pt 4) ℝ := const (C.ν * C.k0) * C.YY 1

/-- The function `e^{iℓϑ}`. -/
def Eph (ℓ : ℤ) : Prof :=
  ⟨fun p => Complex.exp (Complex.I * ℓ * ((C.vth p : ℝ) : ℂ)), by
    have h1 : ContDiff ℝ ∞ (fun p => ((C.vth p : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp C.vth.contDiff
    exact (contDiff_const.mul h1).cexp⟩

theorem Eph_apply (ℓ : ℤ) (p : Pt 4) : C.Eph ℓ p = Complex.exp (Complex.I * ℓ * ((C.vth p : ℝ) : ℂ)) := rfl

theorem Eph_zero : C.Eph 0 = 1 := by
  ext p; rw [Eph_apply]; simp

theorem Eph_add (ℓ ℓ' : ℤ) : C.Eph (ℓ + ℓ') = C.Eph ℓ * C.Eph ℓ' := by
  ext p
  rw [coe_mul, Pi.mul_apply, Eph_apply, Eph_apply, Eph_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem norm_Eph (ℓ : ℤ) (p : Pt 4) : ‖C.Eph ℓ p‖ = 1 := by
  have h : Complex.I * ℓ * ((C.vth p : ℝ) : ℂ) = ((ℓ * C.vth p : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Eph_apply, h, Complex.norm_exp_ofReal_mul_I]

/-- The derivatives of the phase factor. -/
theorem pd_Eph (ℓ : ℤ) (i : Fin 4) : pd i (C.Eph ℓ) = const (Complex.I * ℓ) * rc (pd i C.vth) * C.Eph ℓ := by
  ext p
  have h1 : HasFDerivAt (fun q => ((C.vth q : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (⇑C.vth) p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (C.vth.differentiableAt p).hasFDerivAt
  have h2 := ((h1.const_mul (Complex.I * ℓ)).cexp).fderiv
  change fderiv ℝ (fun q => Complex.exp (Complex.I * ℓ * ((C.vth q : ℝ) : ℂ))) p (Pi.single i 1) = _
  rw [h2]
  change Complex.exp _ * (Complex.I * ℓ * ((fderiv ℝ (⇑C.vth) p (Pi.single i 1) : ℝ) : ℂ)) =
    Complex.I * ℓ * ((fderiv ℝ (⇑C.vth) p (Pi.single i 1) : ℝ) : ℂ) * Complex.exp _
  ring

theorem conj_Eph (ℓ : ℤ) : SF.conj (C.Eph ℓ) = C.Eph (-ℓ) := by
  ext p
  rw [conj_apply, Eph_apply, Eph_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have : (starRingEnd ℂ) (ℓ : ℂ) = ℓ := map_intCast (starRingEnd ℂ) ℓ
  rw [this]; push_cast; ring

theorem rfl4_vth : rfl4 C.vth = -C.vth := by
  have h : rfl4 (const (C.ν * C.k0) : SF (Pt 4) ℝ) = const (C.ν * C.k0) := rfl
  rw [vth, map_mul, h, rfl4_YY]; ring

theorem rfl4_Eph (ℓ : ℤ) : rfl4 (C.Eph ℓ) = C.Eph (-ℓ) := by
  ext p
  have h := congrArg (fun F : SF (Pt 4) ℝ => F p) C.rfl4_vth
  change rfl4 C.vth p = -C.vth p at h
  rw [rfl4_apply] at h
  rw [rfl4_apply, Eph_apply, Eph_apply, h]
  congr 1; push_cast; ring

/-- The phase factor is an eigenfunction of `d_a`. -/
theorem dd_Eph (ℓ : ℤ) (c : Fin 2) : C.dd c (C.Eph ℓ) = const (C.ik ℓ) * rc (C.pa c) * C.Eph ℓ := by
  have h3 : pd 3 C.vth = 0 := by rw [vth, pd_mul, pd_const, pd3_YY]; ring
  have h1 : pd (zi c) C.vth = const (C.ν * C.k0) * C.pa c := by rw [vth, pd_mul, pd_const, pa]; ring
  have hν : ((C.ν⁻¹ : ℝ) : ℂ) * ((C.ν : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ C.ν_pos.ne', Complex.ofReal_one]
  have e : (const ((C.ν⁻¹ : ℝ) : ℂ) : Prof) * (const (Complex.I * ℓ) * const ((C.ν * C.k0 : ℝ) : ℂ)) =
      const (C.ik ℓ) := by
    rw [← map_mul, ← map_mul]; congr 1
    rw [ik]; push_cast; push_cast at hν
    linear_combination (Complex.I * ℓ * (C.k0 : ℂ)) * hν
  rw [dd_eq, pd_Eph, pd_Eph, h3, h1, rc_zero', rc_mul, rc_const, ← e]
  ring

theorem tr_Eph (ℓ : ℤ) : C.tr (C.Eph ℓ) = const (C.ik ℓ) * rc (const C.ν * C.ee 1) * C.Eph ℓ := by
  have h3 : pd 3 C.vth = 0 := by rw [vth, pd_mul, pd_const, pd3_YY]; ring
  have hv : ∀ i, pd i C.vth = const (C.ν * C.k0) * pd i (C.YY 1) := fun i => by rw [vth, pd_mul, pd_const]; ring
  have e : const (C.ik ℓ) * rc (const C.ν * C.ee 1) = const (Complex.I * ℓ) * rc (const (C.ν * C.k0) * C.ee 1) := by
    have e1 : rc (const C.ν * C.ee 1) = const ((C.ν : ℝ) : ℂ) * rc (C.ee 1) := by rw [rc_mul, rc_const]
    have e2 : rc (const (C.ν * C.k0) * C.ee 1) = const ((C.ν * C.k0 : ℝ) : ℂ) * rc (C.ee 1) := by
      rw [rc_mul, rc_const]
    rw [e1, e2, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [ik]; push_cast; ring
  have h2 : rc (const (C.ν * C.k0) * C.ee 1) = rc (pd 0 C.vth) + rc (C.vh 0) * rc (pd 1 C.vth) +
      rc (C.vh 1) * rc (pd 2 C.vth) := by
    rw [← rc_mul, ← rc_mul, ← rc_add, ← rc_add, hv, hv, hv, ee, adz]
    congr 1; ring
  rw [e, h2, tr_eq, pd_Eph, pd_Eph, pd_Eph, pd_Eph, h3, rc_zero']
  ring

/-! ### The evaluation of a family -/

/-- The monomials `w^j e^{iℓϑ}`. -/
def gE (w : Prof) : Multiplicative (ℕ × ℤ) →* Prof where
  toFun i := w ^ i.toAdd.1 * C.Eph i.toAdd.2
  map_one' := by
    change w ^ 0 * C.Eph 0 = 1
    rw [pow_zero, Eph_zero, one_mul]
  map_mul' i j := by
    change w ^ (i.toAdd.1 + j.toAdd.1) * C.Eph (i.toAdd.2 + j.toAdd.2) = _
    rw [pow_add, Eph_add]; ring

/-- **The function `∑ w^j e^{iℓϑ} F_{jℓ}`** represented by a family. -/
def Ev (w : Prof) : Fm →+* Prof :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id Prof) (C.gE w) fun _ _ => Commute.all _ _

variable {C}

theorem Ev_sg (w : Prof) (i : ℕ × ℤ) (F : Prof) : C.Ev w (sg i F) = F * (w ^ i.1 * C.Eph i.2) := by
  rw [Ev, AddMonoidAlgebra.liftNCRingHom_single]; rfl

theorem Ev_io (w F : Prof) : C.Ev w (io F) = F := by
  rw [io_apply, Ev_sg]
  change F * (w ^ 0 * C.Eph 0) = F
  rw [pow_zero, Eph_zero]; ring

theorem Ev_eq {I : Finset (ℕ × ℤ)} {X : Fm} (h : Fm.Sup I X) (w : Prof) :
    C.Ev w X = ∑ i ∈ I, X.co i * (w ^ i.1 * C.Eph i.2) := by
  conv_lhs => rw [eq_sum h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => Ev_sg _ _ _

/-- The terms with `η'` in Lemma 8.2: `∑ j w^{j-1} e^{iℓϑ} F_{jℓ}`. -/
def EvD (C : Config k) (w : Prof) (X : Fm) : Prof :=
  ∑ i ∈ X.coeff.support, X.co i * (const ((i.1 : ℝ) : ℂ) * w ^ (i.1 - 1) * C.Eph i.2)

theorem EvD_eq {I : Finset (ℕ × ℤ)} {X : Fm} (h : Fm.Sup I X) (w : Prof) :
    C.EvD w X = ∑ i ∈ I, X.co i * (const ((i.1 : ℝ) : ℂ) * w ^ (i.1 - 1) * C.Eph i.2) := by
  classical
  have h1 : Fm.Sup X.coeff.support X := fun j hj => Finsupp.notMem_support_iff.1 hj
  have k1 : ∑ i ∈ X.coeff.support, X.co i * (const ((i.1 : ℝ) : ℂ) * w ^ (i.1 - 1) * C.Eph i.2) =
      ∑ i ∈ I ∪ X.coeff.support, X.co i * (const ((i.1 : ℝ) : ℂ) * w ^ (i.1 - 1) * C.Eph i.2) :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [h1 i hi, zero_mul]
  have k2 : ∑ i ∈ I, X.co i * (const ((i.1 : ℝ) : ℂ) * w ^ (i.1 - 1) * C.Eph i.2) =
      ∑ i ∈ I ∪ X.coeff.support, X.co i * (const ((i.1 : ℝ) : ℂ) * w ^ (i.1 - 1) * C.Eph i.2) :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [h i hi, zero_mul]
  rw [EvD, k1, k2]

/-- **Lemma 8.2**, the derivatives `d_a`. -/
theorem Ev_Dd {w : Prof} (hw : ∀ c, C.dd c w = 0) (c : Fin 2) (X : Fm) : C.Ev w (C.Dd c X) = C.dd c (C.Ev w X) := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single i F =>
    change C.Ev w (C.Dd c (sg i F)) = C.dd c (C.Ev w (sg i F))
    have e : C.Dd c (sg i F) = sg i (C.dl i.2 c F) :=
      cmap_sg (fun i => C.dl i.2 c) (fun _ => C.dl_zero_fn _ _) i F
    have hp : ∀ n : ℕ, C.dd c (w ^ n) = 0 := fun n => by
      induction n with
      | zero => rw [pow_zero, Derivation.map_one_eq_zero]
      | succ n ih => rw [pow_succ, Derivation.leibniz, ih, hw, smul_zero, smul_zero, add_zero]
    rw [e, Ev_sg, Ev_sg, Derivation.leibniz, Derivation.leibniz, hp, dd_Eph, dl_eq]
    simp only [smul_eq_mul]; ring

theorem Ev_BrF {w : Prof} (hw : ∀ c, C.dd c w = 0) (X Y : Fm) :
    C.Ev w (C.BrF X Y) = C.brk (C.Ev w X) (C.Ev w Y) := by
  rw [BrF_eq, map_sub, map_mul, map_mul, Ev_Dd hw, Ev_Dd hw, Ev_Dd hw, Ev_Dd hw, brk_eq]

theorem Ev_LF {w : Prof} (hw : ∀ c, C.dd c w = 0) (X : Fm) : C.Ev w (C.LF X) = C.lp (C.Ev w X) := by
  have e2 : C.Ev w 2 = 2 := map_ofNat _ 2
  rw [LF, lapD, map_add, map_add, map_mul, map_mul, map_mul, map_mul, Ev_io, Ev_io, Ev_io, e2, Ev_Dd hw, Ev_Dd hw,
    Ev_Dd hw, Ev_Dd hw, Ev_Dd hw, Ev_Dd hw, lp_eq]

/-- **Lemma 8.2**, the transport: `w' = (hΓ) w + w₁`. -/
theorem Ev_Tr {w w₁ : Prof} (hw : C.tr w = const ((C.hr * C.Γ : ℝ) : ℂ) * w + w₁) (X : Fm) :
    C.tr (C.Ev w X) = C.Ev w (C.Tr X) + w₁ * C.EvD w X := by
  have h1 : Fm.Sup X.coeff.support X := fun j hj => Finsupp.notMem_support_iff.1 hj
  have hT : Fm.Sup X.coeff.support (C.Tr X) := h1.der
  have hp : ∀ n : ℕ, C.tr (w ^ n) = const ((n : ℝ) : ℂ) * w ^ (n - 1) * C.tr w := fun n => by
    induction n with
    | zero => rw [pow_zero, Derivation.map_one_eq_zero]; simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, Nat.add_sub_cancel]
      simp only [smul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have e : w ^ n = w ^ (n - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have e3 : (const (((n + 1 : ℕ) : ℝ) : ℂ) : Prof) = const ((n : ℝ) : ℂ) + 1 := by
          rw [← map_one const, ← map_add]; congr 1; push_cast; ring
        rw [e, e3]; ring
  rw [Ev_eq h1, Ev_eq hT, EvD, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [co_Tr, trl_eq, Derivation.leibniz, Derivation.leibniz, hp, tr_Eph, hw]
  simp only [smul_eq_mul]
  have e4 : (const (((i.1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) : Prof) = const ((i.1 : ℝ) : ℂ) *
      const ((C.hr * C.Γ : ℝ) : ℂ) := by rw [← map_mul]; congr 1; push_cast; ring
  rw [e4]
  rcases Nat.eq_zero_or_pos i.1 with h0 | h0
  · rw [h0]; simp; ring
  · have e : w ^ i.1 = w ^ (i.1 - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel h0]
    rw [e]; ring

/-- Complex conjugation. -/
theorem conj_Ev {w : Prof} (hw : SF.conj w = w) (X : Fm) : SF.conj (C.Ev w X) = C.Ev w (cjF X) := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single i F =>
    change SF.conj (C.Ev w (sg i F)) = C.Ev w (cjF (sg i F))
    have e : cjF (sg i F) = sg (barH i) (SF.conj F) := symH_sg _ _ _
    rw [e, Ev_sg, Ev_sg, map_mul, map_mul, map_pow, hw, conj_Eph]; rfl

/-- The reflection. -/
theorem rfl4_Ev {w : Prof} (hw : rfl4 w = w) (X : Fm) : rfl4 (C.Ev w X) = C.Ev w (rfF X) := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single i F =>
    change rfl4 (C.Ev w (sg i F)) = C.Ev w (rfF (sg i F))
    have e : rfF (sg i F) = sg (barH i) (rfl4 F) := symH_sg _ _ _
    rw [e, Ev_sg, Ev_sg, map_mul, map_mul, map_pow, hw, rfl4_Eph]; rfl

end Config

end MHD
