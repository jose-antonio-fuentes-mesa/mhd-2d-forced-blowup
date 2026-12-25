/-
Section 8.2 of the paper, (8.4): the symmetries of the families.
-/
import Mhd.Stage2.Quad

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The change of sign of the wavenumber. -/
def barH : ℕ × ℤ →+ ℕ × ℤ := AddMonoidHom.prodMap (AddMonoidHom.id ℕ) (-AddMonoidHom.id ℤ)

theorem barH_apply (i : ℕ × ℤ) : barH i = (i.1, -i.2) := rfl
theorem barH_barH (i : ℕ × ℤ) : barH (barH i) = i := by rw [barH_apply, barH_apply]; simp

namespace Fm

/-- A ring homomorphism acting on the components, composed with the change of sign of `ℓ`. -/
def symH (φ : Prof →+* Prof) : Fm →+* Fm :=
  (AddMonoidAlgebra.mapDomainRingHom Prof barH).comp (AddMonoidAlgebra.mapRingHom (ℕ × ℤ) φ)

theorem symH_sg (φ : Prof →+* Prof) (i : ℕ × ℤ) (F : Prof) : symH φ (sg i F) = sg (barH i) (φ F) := by
  rw [symH]
  simp [sg]

theorem co_symH (φ : Prof →+* Prof) (X : Fm) (i : ℕ × ℤ) : co (symH φ X) i = φ (co X (barH i)) := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, co_zero, co_zero, map_zero]
  | add X Y hX hY => rw [map_add, co_add, co_add, hX, hY, map_add]
  | single j F =>
    change co (symH φ (sg j F)) i = φ (co (sg j F) (barH i))
    rw [symH_sg, co_sg, co_sg]
    by_cases h : barH j = i
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, barH_barH])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', barH_barH])), map_zero]

/-- The complex conjugation of families. -/
def cjF : Fm →+* Fm := symH SF.conj
/-- The reflection of families. -/
def rfF : Fm →+* Fm := symH rfl4

theorem co_cjF (X : Fm) (i : ℕ × ℤ) : co (cjF X) i = SF.conj (co X (barH i)) := co_symH _ _ _
theorem co_rfF (X : Fm) (i : ℕ × ℤ) : co (rfF X) i = rfl4 (co X (barH i)) := co_symH _ _ _

theorem cjF_io (F : Prof) : cjF (io F) = io (SF.conj F) := symH_sg _ _ _
theorem rfF_io (F : Prof) : rfF (io F) = io (rfl4 F) := symH_sg _ _ _

end Fm

open Fm

namespace Config

variable {C : Config k}

theorem cjF_Dd (c : Fin 2) (X : Fm) : cjF (C.Dd c X) = C.Dd c (cjF X) := ext_co fun i => by
  rw [co_cjF, co_Dd, co_Dd, co_cjF, ← dl_conj, barH_apply, neg_neg]
theorem rfF_Dd (c : Fin 2) (X : Fm) : rfF (C.Dd c X) = -C.Dd c (rfF X) := ext_co fun i => by
  have h := dl_rfl4 (C := C) (barH i).2 c (X.co (barH i))
  have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
  rw [e] at h
  rw [co_rfF, co_Dd, Fm.co_neg, co_Dd, co_rfF, h, neg_neg]
theorem cjF_Tr (X : Fm) : cjF (C.Tr X) = C.Tr (cjF X) := ext_co fun i => by
  have h := trl_conj (C := C) (barH i) (X.co (barH i))
  have e : ((barH i).1, -(barH i).2) = i := barH_barH i
  rw [e] at h
  rw [co_cjF, co_Tr, co_Tr, co_cjF, h]
theorem rfF_Tr (X : Fm) : rfF (C.Tr X) = C.Tr (rfF X) := ext_co fun i => by
  have h := trl_rfl4 (C := C) (barH i) (X.co (barH i))
  have e : ((barH i).1, -(barH i).2) = i := barH_barH i
  rw [e] at h
  rw [co_rfF, co_Tr, co_Tr, co_rfF, h]
theorem cjF_LF (X : Fm) : cjF (C.LF X) = C.LF (cjF X) := ext_co fun i => by
  have h := lpl_conj (C := C) (barH i).2 (X.co (barH i))
  have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
  rw [e] at h
  rw [co_cjF, co_LF, co_LF, co_cjF, h]
theorem rfF_LF (X : Fm) : rfF (C.LF X) = C.LF (rfF X) := ext_co fun i => by
  have h := lpl_rfl4 (C := C) (barH i).2 (X.co (barH i))
  have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
  rw [e] at h
  rw [co_rfF, co_LF, co_LF, co_rfF, h]
theorem cjF_BF {R : ℝ} {X : Fm} (hX : ∀ i, SupZ R (X.co i)) : cjF (C.BF X) = C.BF (cjF X) :=
  ext_co fun i => by
    have h := Bl_conj (C := C) (hX (barH i)) (barH i).2
    have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
    rw [e] at h
    rw [co_cjF, co_BF, co_BF, co_cjF, h]
theorem rfF_BF {R : ℝ} {X : Fm} (hX : ∀ i, SupZ R (X.co i)) (hp : PerF C.P X) :
    rfF (C.BF X) = C.BF (rfF X) := ext_co fun i => by
  have h := Bl_rfl4 (C := C) (hp (barH i)) (hX (barH i)) (barH i).2
  have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
  rw [e] at h
  rw [co_rfF, co_BF, co_BF, co_rfF, h]

theorem cjF_BrF (X Y : Fm) : cjF (C.BrF X Y) = C.BrF (cjF X) (cjF Y) := by
  simp only [BrF_eq, map_sub, map_mul, cjF_Dd]
theorem rfF_BrF (X Y : Fm) : rfF (C.BrF X Y) = C.BrF (rfF X) (rfF Y) := by
  simp only [BrF_eq, map_sub, map_mul, rfF_Dd]; ring

theorem LF_neg (X : Fm) : C.LF (-X) = -C.LF X := by
  simp only [LF, lapD, map_neg]; ring

theorem BF_add {R : ℝ} {X Y : Fm} (hX : ∀ i, SupZ R (X.co i)) (hY : ∀ i, SupZ R (Y.co i)) :
    C.BF (X + Y) = C.BF X + C.BF Y := ext_co fun i => by
  rw [Fm.co_add, co_BF, co_BF, co_BF, Fm.co_add, Bl_add (hX i) (hY i)]

end Config

/-- **The symmetries (8.4).** -/
structure SymF (A Z : Fm) : Prop where
  cA : cjF A = A
  cZ : cjF Z = Z
  rA : rfF A = -A
  rZ : rfF Z = Z

section Sym

variable {A Z A' Z' : Fm} {C : Config k}

theorem SymF.add (h : SymF A Z) (h' : SymF A' Z') : SymF (A + A') (Z + Z') where
  cA := by rw [map_add, h.cA, h'.cA]
  cZ := by rw [map_add, h.cZ, h'.cZ]
  rA := by rw [map_add, h.rA, h'.rA]; ring
  rZ := by rw [map_add, h.rZ, h'.rZ]

theorem conj_constR (c : ℝ) : SF.conj (const (c : ℂ) : Prof) = const (c : ℂ) := by
  rw [conj_const, Complex.conj_ofReal]

/-- Multiplication by a real constant. -/
theorem SymF.smul (h : SymF A Z) (c : ℝ) : SymF (io (const (c : ℂ)) * A) (io (const (c : ℂ)) * Z) where
  cA := by rw [map_mul, h.cA, cjF_io, conj_constR]
  cZ := by rw [map_mul, h.cZ, cjF_io, conj_constR]
  rA := by
    have e : rfl4 (const (c : ℂ) : Prof) = const (c : ℂ) := rfl
    rw [map_mul, h.rA, rfF_io, e]; ring
  rZ := by
    have e : rfl4 (const (c : ℂ) : Prof) = const (c : ℂ) := rfl
    rw [map_mul, h.rZ, rfF_io, e]

theorem SymF.tr (h : SymF A Z) : SymF (C.Tr A) (C.Tr Z) where
  cA := by rw [Config.cjF_Tr, h.cA]
  cZ := by rw [Config.cjF_Tr, h.cZ]
  rA := by rw [Config.rfF_Tr, h.rA, map_neg]
  rZ := by rw [Config.rfF_Tr, h.rZ]

/-- The quadratic terms are symmetric. -/
theorem SymF.sq {R : ℝ} (h : SymF A Z) (h' : SymF A' Z') (z : ∀ i, SupZ R (Z.co i)) (z' : ∀ i, SupZ R (Z'.co i))
    (p : Config.PerF C.P Z) (p' : Config.PerF C.P Z') : SymF (C.SQA A Z A' Z') (C.SQZ A Z A' Z') where
  cA := by
    rw [Config.SQA, map_mul, map_add, Config.cjF_BrF, Config.cjF_BrF, Config.cjF_BF z, Config.cjF_BF z', h.cA,
      h.cZ, h'.cA, h'.cZ, cjF_io, conj_constR]
  cZ := by
    rw [Config.SQZ, map_mul, map_sub, map_add, map_add, Config.cjF_BrF, Config.cjF_BrF, Config.cjF_BrF,
      Config.cjF_BrF, Config.cjF_BF z, Config.cjF_BF z', Config.cjF_LF, Config.cjF_LF, h.cA, h.cZ, h'.cA,
      h'.cZ, cjF_io, conj_constR]
  rA := by
    have e : rfl4 (const ((C.Γ : ℝ) : ℂ) : Prof) = const ((C.Γ : ℝ) : ℂ) := rfl
    rw [Config.SQA, map_mul, map_add, Config.rfF_BrF, Config.rfF_BrF, Config.rfF_BF z p, Config.rfF_BF z' p',
      h.rA, h.rZ, h'.rA, h'.rZ, rfF_io, e, Config.BrF_neg_right, Config.BrF_neg_right]
    ring
  rZ := by
    have e : rfl4 (const ((C.Γ : ℝ) : ℂ) : Prof) = const ((C.Γ : ℝ) : ℂ) := rfl
    rw [Config.SQZ, map_mul, map_sub, map_add, map_add, Config.rfF_BrF, Config.rfF_BrF, Config.rfF_BrF,
      Config.rfF_BrF, Config.rfF_BF z p, Config.rfF_BF z' p', Config.rfF_LF, Config.rfF_LF, h.rA, h.rZ, h'.rA,
      h'.rZ, rfF_io, e, Config.LF_neg, Config.LF_neg, Config.BrF_neg_right, Config.BrF_neg_right,
      Config.BrF_neg_left, Config.BrF_neg_left]
    ring

/-- The symmetries of the components. -/
theorem SymF.coA (h : SymF A Z) (i : ℕ × ℤ) : SF.conj (A.co i) = A.co (barH i) ∧ rfl4 (A.co i) = -A.co (barH i) := by
  constructor
  · have := co_cjF A (barH i)
    rw [h.cA, barH_barH] at this; exact this.symm
  · have := co_rfF A (barH i)
    rw [h.rA, barH_barH, Fm.co_neg] at this; exact this.symm

theorem SymF.coZ (h : SymF A Z) (i : ℕ × ℤ) : SF.conj (Z.co i) = Z.co (barH i) ∧ rfl4 (Z.co i) = Z.co (barH i) := by
  constructor
  · have := co_cjF Z (barH i)
    rw [h.cZ, barH_barH] at this; exact this.symm
  · have := co_rfF Z (barH i)
    rw [h.rZ, barH_barH] at this; exact this.symm

theorem SymF.mk_co (cA : ∀ i, SF.conj (A.co i) = A.co (barH i)) (cZ : ∀ i, SF.conj (Z.co i) = Z.co (barH i))
    (rA : ∀ i, rfl4 (A.co i) = -A.co (barH i)) (rZ : ∀ i, rfl4 (Z.co i) = Z.co (barH i)) : SymF A Z where
  cA := ext_co fun i => by rw [co_cjF, cA, barH_barH]
  cZ := ext_co fun i => by rw [co_cjF, cZ, barH_barH]
  rA := ext_co fun i => by rw [co_rfF, rA, barH_barH]; rfl
  rZ := ext_co fun i => by rw [co_rfF, rZ, barH_barH]

end Sym

end MHD
