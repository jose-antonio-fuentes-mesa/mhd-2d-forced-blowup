/-
Section 8.2 of the paper: the stream functions of a family, and the quadratic expressions of Lemma 8.6.
-/
import Mhd.Stage2.Waves

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

namespace Config

variable (C : Config k)

/-! ### The errors at zero -/

theorem Xl_zero_fn (ℓ : ℤ) (i : ℕ) : C.Xl ℓ 0 i = 0 := by
  have h := Xl_add (C := C) ℓ 0 0 i
  rw [add_zero] at h; exact left_eq_add.1 h
theorem lrl_zero_fn (ℓ : ℤ) : C.lrl ℓ 0 = 0 := by
  have h := lrl_add (C := C) ℓ 0 0
  rw [add_zero] at h; exact left_eq_add.1 h
theorem Xi_zero_fn (i : ℕ) : C.Xi 0 i = 0 := by
  have h := Xi_add (C := C) 0 0 i
  rw [add_zero] at h; exact left_eq_add.1 h
theorem lr_zero_fn : C.lr 0 = 0 := by
  have h := lr_add (C := C) 0 0
  rw [add_zero] at h; exact left_eq_add.1 h

theorem El_zero (ℓ : ℤ) : C.El ℓ 0 = 0 := by
  rw [El, Ef, Xi_zero_fn, Xl_zero_fn, lr_zero_fn, lrl_zero_fn, ite_self]

theorem Esl_zero (ℓ : ℤ) : C.Esl ℓ 0 = 0 := by
  have h1 := lp_Bo (C := C) (PerT.zero (P := C.P))
  have h2 : C.Ef 0 = 0 := by rw [Ef, Xi_zero_fn, lr_zero_fn]
  have h3 : C.lp 0 = 0 := by rw [lp_eq]; simp
  rw [Bo_zero, h2, h3, zero_add, zero_add] at h1
  rw [Esl, ← h1, ite_self]

/-! ### Families -/

/-- The stream functions of a family of vorticities. -/
def BF (Z : Fm) : Fm := Fm.cmap (fun i => C.Bl i.2) (fun _ => C.Bl_zero _) Z
/-- The fast errors. -/
def ElF (Z : Fm) : Fm := Fm.cmap (fun i => C.El i.2) (fun _ => C.El_zero _) Z
/-- The slow errors. -/
def EsF (Z : Fm) : Fm := Fm.cmap (fun i => C.Esl i.2) (fun _ => C.Esl_zero _) Z

theorem co_BF (Z : Fm) (i : ℕ × ℤ) : (C.BF Z).co i = C.Bl i.2 (Z.co i) := rfl
theorem co_ElF (Z : Fm) (i : ℕ × ℤ) : (C.ElF Z).co i = C.El i.2 (Z.co i) := rfl
theorem co_EsF (Z : Fm) (i : ℕ × ℤ) : (C.EsF Z).co i = C.Esl i.2 (Z.co i) := rfl

variable {C}

theorem LF_BF {Z : Fm} (h : PerF C.P Z) : C.LF (C.BF Z) = Z + C.ElF Z + C.EsF Z :=
  Fm.ext_co fun i => by
    rw [co_LF, co_BF, lpl_Bl _ _ (h i), Fm.co_add, Fm.co_add, co_ElF, co_EsF]

theorem BrF_neg_right (X Y : Fm) : C.BrF X (-Y) = -C.BrF X Y := by simp only [BrF_eq, map_neg]; ring
theorem BrF_neg_left (X Y : Fm) : C.BrF (-X) Y = -C.BrF X Y := by simp only [BrF_eq, map_neg]; ring
theorem BrF_sub_right (X Y Y' : Fm) : C.BrF X (Y - Y') = C.BrF X Y - C.BrF X Y' := by
  rw [sub_eq_add_neg, BrF_add_right, BrF_neg_right, ← sub_eq_add_neg]
theorem BrF_comm (X Y : Fm) : C.BrF Y X = -C.BrF X Y := by simp only [BrF_eq]; ring

variable (C)

/-- The quadratic terms of the equation for the potential, symmetrised. -/
def SQA (A Z A' Z' : Fm) : Fm := Fm.io (const ((C.Γ : ℝ) : ℂ)) * (C.BrF (C.BF Z) A' + C.BrF (C.BF Z') A)

/-- The quadratic terms of the equation for the vorticity, symmetrised. -/
def SQZ (A Z A' Z' : Fm) : Fm := Fm.io (const ((C.Γ : ℝ) : ℂ)) *
  (C.BrF (C.BF Z) Z' + C.BrF (C.BF Z') Z - (C.BrF A (C.LF A') + C.BrF A' (C.LF A)))

/-- The bracket of two components. -/
def brl (ℓ ℓ' : ℤ) (F K : Prof) : Prof := C.dl ℓ 0 F * C.dl ℓ' 1 K - C.dl ℓ 1 F * C.dl ℓ' 0 K

/-- The terms of `SQA`. -/
def tA (A Z A' Z' : Fm) (p : (ℕ × ℤ) × ℕ × ℤ) : Prof :=
  C.brl p.1.2 p.2.2 (C.Bl p.1.2 (Z.co p.1)) (A'.co p.2) - C.brl p.1.2 p.2.2 (A.co p.1) (C.Bl p.2.2 (Z'.co p.2))

/-- The terms of `SQZ`. -/
def tZ (A Z A' Z' : Fm) (p : (ℕ × ℤ) × ℕ × ℤ) : Prof :=
  C.brl p.1.2 p.2.2 (C.Bl p.1.2 (Z.co p.1)) (Z'.co p.2) - C.brl p.1.2 p.2.2 (Z.co p.1) (C.Bl p.2.2 (Z'.co p.2)) -
    (C.brl p.1.2 p.2.2 (A.co p.1) (C.lpl p.2.2 (A'.co p.2)) -
      C.brl p.1.2 p.2.2 (C.lpl p.1.2 (A.co p.1)) (A'.co p.2))

variable {C}

theorem Sup_BF {s : Finset (ℕ × ℤ)} {Z : Fm} (h : Fm.Sup s Z) : Fm.Sup s (C.BF Z) := h.cmap _

theorem co_BrF' {s s' : Finset (ℕ × ℤ)} {X Y : Fm} (hX : Fm.Sup s X) (hY : Fm.Sup s' Y) (m : ℕ × ℤ) :
    (C.BrF X Y).co m = ∑ p ∈ (s ×ˢ s').filter (fun p => p.1 + p.2 = m),
      C.brl p.1.2 p.2.2 (X.co p.1) (Y.co p.2) := by
  rw [co_BrF C hX hY, Finset.sum_filter]; rfl

theorem co_SQA {I I' : Finset (ℕ × ℤ)} {A Z A' Z' : Fm} (hA : Fm.Sup I A) (hZ : Fm.Sup I Z)
    (hA' : Fm.Sup I' A') (hZ' : Fm.Sup I' Z') (m : ℕ × ℤ) : (C.SQA A Z A' Z').co m =
      const ((C.Γ : ℝ) : ℂ) * ∑ p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m), C.tA A Z A' Z' p := by
  have e : C.BrF (C.BF Z) A' + C.BrF (C.BF Z') A = C.BrF (C.BF Z) A' - C.BrF A (C.BF Z') := by
    rw [BrF_comm A (C.BF Z')]; ring
  rw [SQA, Fm.co_io_mul, e, Fm.co_sub, co_BrF' (Sup_BF hZ) hA', co_BrF' hA (Sup_BF hZ'),
    ← Finset.sum_sub_distrib]
  rfl

theorem co_SQZ {I I' : Finset (ℕ × ℤ)} {A Z A' Z' : Fm} (hA : Fm.Sup I A) (hZ : Fm.Sup I Z)
    (hA' : Fm.Sup I' A') (hZ' : Fm.Sup I' Z') (m : ℕ × ℤ) : (C.SQZ A Z A' Z').co m =
      const ((C.Γ : ℝ) : ℂ) * ∑ p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m), C.tZ A Z A' Z' p := by
  have e : C.BrF (C.BF Z) Z' + C.BrF (C.BF Z') Z - (C.BrF A (C.LF A') + C.BrF A' (C.LF A)) =
      C.BrF (C.BF Z) Z' - C.BrF Z (C.BF Z') - (C.BrF A (C.LF A') - C.BrF (C.LF A) A') := by
    rw [BrF_comm Z (C.BF Z'), BrF_comm (C.LF A) A']; ring
  rw [SQZ, Fm.co_io_mul, e, Fm.co_sub, Fm.co_sub, Fm.co_sub, co_BrF' (Sup_BF hZ) hZ', co_BrF' hZ (Sup_BF hZ'),
    co_BrF' hA (C.Sup_LF hA'), co_BrF' (C.Sup_LF hA) hA', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp only [co_LF, co_BF]
  rfl

/-! ### The averages -/

variable (C)

/-- The second formula of (8.7), without the powers of `ν`. -/
def dQF (X Y : Fm) (j : ℕ) : Prof :=
  pd 2 (pd 1 (C.av ((C.QF 0 0 X Y).co (j, 0)))) + pd 2 (pd 2 (C.av ((C.QF 0 1 X Y).co (j, 0)))) -
    pd 1 (pd 1 (C.av ((C.QF 1 0 X Y).co (j, 0)))) - pd 1 (pd 2 (C.av ((C.QF 1 1 X Y).co (j, 0))))

/-- The first formula of (8.7), without the powers of `ν`. -/
def dBF (X Y : Fm) (j : ℕ) : Prof :=
  pd 2 (C.av ((C.Dd 0 X * Y).co (j, 0))) - pd 1 (C.av ((C.Dd 1 X * Y).co (j, 0)))

variable {C}

theorem nav_co_BrF {X Y : Fm} (hX : PerF C.P X) (hY : PerF C.P Y) (j : ℕ) :
    C.nav ((C.BrF X Y).co (j, 0)) = const ((C.ν : ℝ) : ℂ) * C.dBF X Y j := by
  have hν := ν_mul_inv4 (C := C)
  rw [nav, av_co_BrF hX hY, dBF]
  linear_combination const ((C.ν : ℝ) : ℂ) * (pd 2 (C.av ((C.Dd 0 X * Y).co (j, 0))) -
    pd 1 (C.av ((C.Dd 1 X * Y).co (j, 0)))) * hν

theorem nav_co_BrF_LF {X Y : Fm} (hX : PerF C.P X) (hY : PerF C.P Y) (j : ℕ) :
    C.nav ((C.BrF X (C.LF Y) + C.BrF Y (C.LF X)).co (j, 0)) = C.dQF X Y j := by
  have hν := ν_mul_inv4 (C := C)
  rw [nav, av_co_BrF_LF hX hY, dQF]
  linear_combination (pd 2 (pd 1 (C.av ((C.QF 0 0 X Y).co (j, 0)))) +
    pd 2 (pd 2 (C.av ((C.QF 0 1 X Y).co (j, 0)))) - pd 1 (pd 1 (C.av ((C.QF 1 0 X Y).co (j, 0)))) -
      pd 1 (pd 2 (C.av ((C.QF 1 1 X Y).co (j, 0))))) *
    (const ((C.ν : ℝ) : ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) + 1) * hν

theorem _root_.MHD.VanIn.dl {R : ℝ} {F : Prof} (h : VanIn R F) (ℓ : ℤ) (c : Fin 2) : VanIn R (C.dl ℓ c F) := by
  rw [dl_eq]; exact (h.dd C c).add (h.mul_left _)

/-- The slow errors do not contribute to the averages. -/
theorem cut_BrF_Es {s s' : Finset (ℕ × ℤ)} {X W : Fm} (hX : Fm.Sup s X) (hW : Fm.Sup s' W)
    (hp : PerF C.P W) (hz : ∀ i, SupZ 1 (W.co i)) (m : ℕ × ℤ) {χ : Prof} (hχ : SupZ (3 / 2) χ) :
    χ * (C.BrF X (C.EsF W)).co m = 0 := by
  have hE : Fm.Sup s' (C.EsF W) := hW.cmap _
  have hv : ∀ i, VanIn 2 ((C.EsF W).co i) := fun i => by
    rw [co_EsF, Esl]
    split_ifs with h
    · exact fun p h1 h2 => Es_eq_zero (hp i) (hz i) h1 h2
    · exact fun p _ _ => EventuallyEq.rfl
  rw [co_BrF' hX hE, Finset.mul_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  refine hχ.mul_van (r := 2) ?_ (by norm_num)
  have h3 := (((hv p.2).dl (C := C) p.2.2 1).mul_left (C.dl p.1.2 0 (X.co p.1))).add
    (((hv p.2).dl (C := C) p.2.2 0).mul_left (-C.dl p.1.2 1 (X.co p.1)))
  have e : C.brl p.1.2 p.2.2 (X.co p.1) ((C.EsF W).co p.2) =
      C.dl p.1.2 0 (X.co p.1) * C.dl p.2.2 1 ((C.EsF W).co p.2) +
        -C.dl p.1.2 1 (X.co p.1) * C.dl p.2.2 0 ((C.EsF W).co p.2) := by rw [brl]; ring
  rw [e]; exact h3

theorem perF_BF {Z : Fm} (h : PerF C.P Z) : PerF C.P (C.BF Z) := fun i => (h i).Bl _
theorem perF_LF {Z : Fm} (h : PerF C.P Z) : PerF C.P (C.LF Z) := fun i => by rw [co_LF]; exact (h i).lpl _
theorem perF_ElF {Z : Fm} (h : PerF C.P Z) : PerF C.P (C.ElF Z) := fun i => by
  rw [co_ElF, El]
  split_ifs
  · exact ((h i).Xi _).lr
  · exact ((h i).Xl _ _).lrl _

/-- **The averages of the quadratic terms.** -/
theorem nav_SQZ {I I' : Finset (ℕ × ℤ)} {A Z A' Z' : Fm} (hZ : Fm.Sup I Z) (hZ' : Fm.Sup I' Z') (pA : PerF C.P A) (pZ : PerF C.P Z) (pA' : PerF C.P A')
    (pZ' : PerF C.P Z') (zZ : ∀ i, SupZ 1 (Z.co i)) (zZ' : ∀ i, SupZ 1 (Z'.co i)) (j : ℕ)
    (hs : SupZ 1 ((C.SQZ A Z A' Z').co (j, 0))) :
    C.nav ((C.SQZ A Z A' Z').co (j, 0)) = const ((C.Γ : ℝ) : ℂ) * (rc (cutz 1 (3 / 2)) *
      (C.dQF (C.BF Z) (C.BF Z') j - C.dQF A A' j -
        const ((C.ν : ℝ) : ℂ) * (C.dBF (C.BF Z) (C.ElF Z') j + C.dBF (C.BF Z') (C.ElF Z) j))) := by
  set χ : Prof := rc (cutz 1 (3 / 2)) with hχ
  have hχs : Slow χ := Slow.rc (slow_cutz _ _)
  have hχz : SupZ (3 / 2) χ := (supZ_cutz (by norm_num) (by norm_num)).ofReal
  have hχT : χ * (C.SQZ A Z A' Z').co (j, 0) = (C.SQZ A Z A' Z').co (j, 0) := by
    ext p
    by_cases hp : 1 < |p 1| ∨ 1 < |p 2|
    · rw [coe_mul, Pi.mul_apply, hs.apply hp, mul_zero]
    · rw [not_or, not_lt, not_lt] at hp
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
      have hx : |x| ≤ 1 := hp.1
      have hy : |y| ≤ 1 := hp.2
      change ((cut 1 (3 / 2) x * cut 1 (3 / 2) y : ℝ) : ℂ) * _ = _
      rw [cut_eq_one (by norm_num) (by norm_num) hx, cut_eq_one (by norm_num) (by norm_num) hy]
      simp
  have e1 := cut_BrF_Es (C := C) (Sup_BF (C := C) hZ) hZ' pZ' zZ' (j, 0) hχz
  have e2 := cut_BrF_Es (C := C) (Sup_BF (C := C) hZ') hZ pZ zZ (j, 0) hχz
  have l1 : Z = C.LF (C.BF Z) - C.ElF Z - C.EsF Z := by rw [LF_BF pZ]; ring
  have l2 : Z' = C.LF (C.BF Z') - C.ElF Z' - C.EsF Z' := by rw [LF_BF pZ']; ring
  have hS : C.SQZ A Z A' Z' = Fm.io (const ((C.Γ : ℝ) : ℂ)) *
      ((C.BrF (C.BF Z) (C.LF (C.BF Z')) + C.BrF (C.BF Z') (C.LF (C.BF Z))) -
        (C.BrF A (C.LF A') + C.BrF A' (C.LF A)) - C.BrF (C.BF Z) (C.ElF Z') - C.BrF (C.BF Z') (C.ElF Z) -
        C.BrF (C.BF Z) (C.EsF Z') - C.BrF (C.BF Z') (C.EsF Z)) := by
    have b1 : C.BrF (C.BF Z) Z' = C.BrF (C.BF Z) (C.LF (C.BF Z')) - C.BrF (C.BF Z) (C.ElF Z') -
        C.BrF (C.BF Z) (C.EsF Z') := by
      conv_lhs => rw [l2]
      rw [BrF_sub_right, BrF_sub_right]
    have b2 : C.BrF (C.BF Z') Z = C.BrF (C.BF Z') (C.LF (C.BF Z)) - C.BrF (C.BF Z') (C.ElF Z) -
        C.BrF (C.BF Z') (C.EsF Z) := by
      conv_lhs => rw [l1]
      rw [BrF_sub_right, BrF_sub_right]
    rw [SQZ, b1, b2]; ring
  have hnavχ : ∀ F, C.nav (χ * F) = χ * C.nav F := fun F => by rw [nav, av_slow_mul hχs, nav]; ring
  have hnavc : ∀ (c : ℂ) F, C.nav (const c * F) = const c * C.nav F := fun c F => by
    rw [nav, av_const_mul, nav]; ring
  have key : (C.SQZ A Z A' Z').co (j, 0) = const ((C.Γ : ℝ) : ℂ) * (χ *
      ((C.BrF (C.BF Z) (C.LF (C.BF Z')) + C.BrF (C.BF Z') (C.LF (C.BF Z))).co (j, 0) -
        (C.BrF A (C.LF A') + C.BrF A' (C.LF A)).co (j, 0) - (C.BrF (C.BF Z) (C.ElF Z')).co (j, 0) -
        (C.BrF (C.BF Z') (C.ElF Z)).co (j, 0))) := by
    rw [← hχT, hS, Fm.co_io_mul, Fm.co_sub, Fm.co_sub, Fm.co_sub, Fm.co_sub, Fm.co_sub]
    linear_combination -const ((C.Γ : ℝ) : ℂ) * e1 - const ((C.Γ : ℝ) : ℂ) * e2
  rw [key, hnavc, hnavχ, nav_sub, nav_sub, nav_sub, nav_co_BrF_LF (perF_BF pZ) (perF_BF pZ'),
    nav_co_BrF_LF pA pA', nav_co_BrF (perF_BF pZ) (perF_ElF pZ'), nav_co_BrF (perF_BF pZ') (perF_ElF pZ)]
  ring

end Config

end MHD
