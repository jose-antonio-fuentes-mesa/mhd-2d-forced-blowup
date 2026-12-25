/-
Section 8.2 of the paper: the base flow as a family with one component, and the linear terms.
-/
import Mhd.Stage2.Sym

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem co_io (F : Prof) (i : ℕ × ℤ) : co (io F) i = if (0 : ℕ × ℤ) = i then F else 0 := co_sg _ _ _
theorem co_io_zero (F : Prof) : co (io F) 0 = F := by rw [co_io, ite_eq_left rfl]
theorem co_io_ne {i : ℕ × ℤ} (h : i ≠ 0) (F : Prof) : co (io F) i = 0 := by rw [co_io, ite_eq_right (Ne.symm h)]
theorem sup_io (F : Prof) : Fm.Sup {0} (io F) := fun _ hi =>
  co_io_ne (fun h => hi (Finset.mem_singleton.2 h)) F

theorem cmap_io (T : ℕ × ℤ → Prof → Prof) (h0 : ∀ j, T j 0 = 0) (F : Prof) :
    cmap T h0 (io F) = io (T 0 F) := cmap_sg _ _ _ _

namespace Config

variable {C : Config k}

theorem Dd_io (c : Fin 2) (F : Prof) : C.Dd c (io F) = io (C.dd c F) := by
  refine ext_co fun i => ?_
  rw [co_Dd, co_io, co_io]
  split_ifs with h
  · rw [← h]; exact dl_wave0 C c F
  · exact C.dl_zero_fn _ _
theorem Tr_io (F : Prof) : C.Tr (io F) = io (C.tr F) := by
  refine ext_co fun i => ?_
  rw [co_Tr, co_io, co_io]
  split_ifs with h
  · rw [← h]; exact trl_00 C F
  · exact C.trl_zero_fn _
theorem LF_io (F : Prof) : C.LF (io F) = io (C.lp F) := by
  refine ext_co fun i => ?_
  rw [co_LF, co_io, co_io]
  split_ifs with h
  · rw [← h]; exact C.lpl_wave0 F
  · simp [lpl, dl_zero_fn]
theorem BF_io (F : Prof) : C.BF (io F) = io (C.Bo F) := by
  rw [BF, cmap_io]; congr 1

theorem co_BrF_io_left (F : Prof) (X : Fm) (i : ℕ × ℤ) : (C.BrF (io F) X).co i =
    C.dd 0 F * C.dl i.2 1 (X.co i) - C.dd 1 F * C.dl i.2 0 (X.co i) := by
  rw [BrF_eq, Dd_io, Dd_io, Fm.co_sub, co_io_mul, co_io_mul]; rfl
theorem co_BrF_io_right (F : Prof) (X : Fm) (i : ℕ × ℤ) : (C.BrF X (io F)).co i =
    C.dl i.2 0 (X.co i) * C.dd 1 F - C.dl i.2 1 (X.co i) * C.dd 0 F := by
  rw [BrF_comm (io F) X, Fm.co_neg, co_BrF_io_left]; ring

theorem PerF_io {F : Prof} (h : PerT C.P F) : PerF C.P (io F) := fun i => by
  rw [co_io]; split_ifs
  · exact h
  · exact PerT.zero

/-- The linear terms, for a component without magnetic part. -/
theorem co_linZ (Ab Zb : Prof) {A' Z' : Fm} {i : ℕ × ℤ} (h : A'.co i = 0) :
    (C.Tr Z' + C.SQZ (io Ab) (io Zb) A' Z').co i = C.LZl Zb i (Z'.co i) := by
  have hl : C.lpl i.2 0 = 0 := by simp [lpl, dl_zero_fn]
  rw [SQZ, BF_io, LF_io, Fm.co_add, co_io_mul, Fm.co_sub, Fm.co_add, Fm.co_add, co_BrF_io_left, co_BrF_io_right,
    co_BrF_io_left, co_BrF_io_right, co_Tr, co_BF, co_LF, h, hl, dl_zero_fn, dl_zero_fn, LZl]
  ring

end Config

/-! ### The base flow -/

section Base

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ}

/-- The base flow is in the class `𝖷`. -/
theorem baseWX (hS : Stage1 n A0 A Z) : WX {0} (fun _ => 0) (fun C => io (A C)) (fun C => io (Z C)) where
  supA C := sup_io _
  supZ C := sup_io _
  perA C := Config.PerF_io (hS.inX.perA C)
  perZ C := Config.PerF_io (hS.inX.perZ C)
  zA C i := by rw [co_io]; split_ifs; exacts [hS.inX.supA C, SupZ.zero]
  zZ C i := by rw [co_io]; split_ifs; exacts [hS.inX.supZ C, SupZ.zero]
  clA i := by
    by_cases h : i = 0
    · refine hS.inX.clA.wwToJ2.congr' fun C => ?_
      rw [h, co_io_zero]
    · exact (isO_zero_wt one1_nonneg).congr' fun C => (co_io_ne h _).symm
  clZ i := by
    by_cases h : i = 0
    · refine hS.inX.clZ.wwToJ2.congr' fun C => ?_
      rw [h, co_io_zero]
    · exact (isO_zero_wt one1_nonneg).congr' fun C => (co_io_ne h _).symm
  clM i _ := by
    by_cases h : i = 0
    · refine hS.inX.clM.wwToJ2.congr' fun C => ?_
      rw [h, co_io_zero]
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [co_io_ne h, Config.nav, Config.av_zero, mul_zero]
  wA C i hi := co_io_ne (fun h => hi (by rw [h]; rfl)) _
  wZ i hi := WaveF.zero.congr' fun C => (co_io_ne (fun h => hi (by rw [h]; rfl)) _).symm
  vA := Eventually.of_forall fun C i => by
    rw [co_io]; split_ifs; exacts [vanC_Ab hS C, VanC.zero]
  vZ := Eventually.of_forall fun C i c => by
    rw [co_io]; split_ifs with h
    · rw [← h]
      change VanK C (C.dl 0 c (Z C))
      rw [Config.dl_wave0]; exact vanK_dd_Zb hS C c
    · rw [Config.dl_zero_fn]; exact VanK.zero
  vN := Eventually.of_forall fun C i hi => by rw [co_io_ne hi]; exact VanK.zero

/-- The base flow is symmetric. -/
theorem baseSym (hS : Stage1 n A0 A Z) (C : Config k) : SymF (io (A C)) (io (Z C)) where
  cA := by rw [cjF_io, hS.sym.conjA]
  cZ := by rw [cjF_io, hS.sym.conjZ]
  rA := by rw [rfF_io, hS.sym.rflA, map_neg]
  rZ := by rw [rfF_io, hS.sym.rflZ]

end Base

/-! ### The linear terms of the equations -/

/-- The part `𝓣X' + 𝖰(X^b, X')` of the residual that is linear in the waves. -/
def linA (C : Config k) (Ab Zb : Prof) (A' Z' : Fm) : Fm := C.Tr A' + C.SQA (io Ab) (io Zb) A' Z'
/-- The part `𝓣X' + 𝖰(X^b, X')` of the residual that is linear in the waves. -/
def linZ (C : Config k) (Ab Zb : Prof) (A' Z' : Fm) : Fm := C.Tr Z' + C.SQZ (io Ab) (io Zb) A' Z'

/-- The exponents of the products with the base flow. -/
def eQ (ex : ℕ × ℤ → ℤ) : ℕ × ℤ → ℤ := fun i => if i.2 = 0 then ex i - 1 else 200 + ex i

theorem qexp_base (I : Finset (ℕ × ℤ)) (ex : ℕ × ℤ → ℤ) : QExp {0} I (fun _ => 0) ex (eQ ex) := by
  intro i hi i' _
  obtain rfl := Finset.mem_singleton.1 hi
  have h0 : (0 : ℕ × ℤ) + i' = i' := zero_add i'
  rw [h0]
  constructor
  · intro _ h; rw [eQ, ite_eq_left h]; linarith
  · intro h
    have h' : i'.2 ≠ 0 := by rcases h with h | h; exacts [absurd rfl h, h]
    rw [eQ, ite_eq_right h']; linarith

theorem sumI_zero (I : Finset (ℕ × ℤ)) : sumI {0} I ⊆ I := fun m hm => by
  obtain ⟨i, hi, i', hi', rfl⟩ := mem_sumI hm
  obtain rfl := Finset.mem_singleton.1 hi
  rwa [zero_add]

section Lin

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ} {I : Finset (ℕ × ℤ)} {ex E : ℕ × ℤ → ℤ} {A' Z' SA SZ : Config k → Fm}

/-- **The sum of a source and of the linear terms.** The hypotheses are the bounds of the components with
`ℓ = 0`, without the products with the base flow, and those of the components with `ℓ ≠ 0`. -/
theorem lin_WY (hS : Stage1 n A0 A Z) (hx : WX I ex A' Z')
    (sA : ∀ C, Fm.Sup I (SA C)) (sZ : ∀ C, Fm.Sup I (SZ C)) (pA : ∀ C, Config.PerF C.P (SA C))
    (pZ : ∀ C, Config.PerF C.P (SZ C)) (zA : ∀ C i, SupZ 1 ((SA C).co i)) (zZ : ∀ C i, SupZ 1 ((SZ C).co i))
    (hE : ∀ i ∈ I, i.2 = 0 → ex i - 1 ≤ E i)
    (cA : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => (SA C).co i + C.trl i ((A' C).co i)) (Wt (E i) one1))
    (cZ : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => (SZ C).co i + C.trl i ((Z' C).co i)) (Wt (E i) one1))
    (cM : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => C.nav ((SZ C).co i + C.trl i ((Z' C).co i))) (Wt (E i + 210) one1))
    (wA : ∀ i : ℕ × ℤ, i.2 ≠ 0 → Negl (fun C => (SA C).co i))
    (wZ : ∀ i : ℕ × ℤ, i.2 ≠ 0 → RingF (E i) (fun C => (SZ C).co i + C.LZl (Z C) i ((Z' C).co i)))
    (vA : ∀ᶠ C in ev k, ∀ i : ℕ × ℤ, i.2 = 0 → VanC C ((SA C).co i))
    (vZ : ∀ᶠ C in ev k, ∀ i : ℕ × ℤ, i.2 = 0 → VanK C ((SZ C).co i))
    (vZ' : ∀ᶠ C in ev k, ∀ i : ℕ × ℤ, i.2 = 0 → VanK C ((Z' C).co i)) :
    WY I E (fun C => SA C + linA C (A C) (Z C) (A' C) (Z' C)) (fun C => SZ C + linZ C (A C) (Z C) (A' C) (Z' C)) := by
  have hb := baseWX hS
  have Q := quad hb hx (qexp_base I ex)
  have eA : ∀ (C : Config k) i, (SA C + linA C (A C) (Z C) (A' C) (Z' C)).co i =
      (SA C).co i + C.trl i ((A' C).co i) + (C.SQA (io (A C)) (io (Z C)) (A' C) (Z' C)).co i := fun C i => by
    rw [linA, Fm.co_add, Fm.co_add, Config.co_Tr, add_assoc]
  have eZ : ∀ (C : Config k) i, (SZ C + linZ C (A C) (Z C) (A' C) (Z' C)).co i =
      (SZ C).co i + C.trl i ((Z' C).co i) + (C.SQZ (io (A C)) (io (Z C)) (A' C) (Z' C)).co i := fun C i => by
    rw [linZ, Fm.co_add, Fm.co_add, Config.co_Tr, add_assoc]
  -- the products with the base flow, for the components without wave
  have hQ : ∀ i : ℕ × ℤ, i.2 = 0 → i ∈ I → eQ ex i ≤ E i := fun i h0 hi => by
    rw [eQ, ite_eq_left h0]; exact hE i hi h0
  have tz : ∀ (C : Config k) (i : ℕ × ℤ) {F : Prof}, SupZ 1 F → SupZ 1 (C.trl i F) := fun C i F h =>
    h.tr.add (h.mul_left _)
  refine ⟨fun C i hi => ?_, fun C i hi => ?_, fun C i => ?_, fun C i => ?_, fun C i => ?_, fun C i => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [eA, sA C i hi, hx.supA C i hi, Config.trl_zero_fn, Q.supA C i (fun h => hi (sumI_zero I h))]; simp
  · rw [eZ, sZ C i hi, hx.supZ C i hi, Config.trl_zero_fn, Q.supZ C i (fun h => hi (sumI_zero I h))]; simp
  · rw [eA]; exact ((pA C i).add ((hx.perA C i).trl i)).add (Q.perA C i)
  · rw [eZ]; exact ((pZ C i).add ((hx.perZ C i).trl i)).add (Q.perZ C i)
  · rw [eA]; exact ((zA C i).add (tz C i (hx.zA C i))).add (Q.zA C i)
  · rw [eZ]; exact ((zZ C i).add (tz C i (hx.zZ C i))).add (Q.zZ C i)
  · by_cases hI : i ∈ I
    · exact ((cA i hi).add ((Q.clA i hi).up (hQ i hi hI))).congr' fun C => (eA C i).symm
    · refine (cA i hi).congr' fun C => ?_
      rw [eA, Q.supA C i (fun h => hI (sumI_zero I h)), add_zero]
  · by_cases hI : i ∈ I
    · exact ((cZ i hi).add ((Q.clZ i hi).up (hQ i hi hI))).congr' fun C => (eZ C i).symm
    · refine (cZ i hi).congr' fun C => ?_
      rw [eZ, Q.supZ C i (fun h => hI (sumI_zero I h)), add_zero]
  · by_cases hI : i ∈ I
    · refine ((cM i hi).add ((Q.clM i hi).up (by linarith [hQ i hi hI]))).congr' fun C => ?_
      rw [eZ, nav_add' (_ + _) _]
    · refine (cM i hi).congr' fun C => ?_
      rw [eZ, Q.supZ C i (fun h => hI (sumI_zero I h)), add_zero]
  · refine ((wA i hi).add (Q.wA i hi)).congr' fun C => ?_
    rw [eA, hx.wA C i hi, Config.trl_zero_fn, add_zero]
  · refine (wZ i hi).congr' fun C => ?_
    rw [← Config.co_linZ (A C) (Z C) (A' := A' C) (hx.wA C i hi)]; rfl
  · filter_upwards [vA, Q.vA, hx.vA] with C a b c i hi
    rw [eA]; exact ((a i hi).add ((c i).trl i)).add (b i hi)
  · filter_upwards [vZ, Q.vZ, vZ'] with C a b c i hi
    rw [eZ]; exact ((a i hi).add ((c i hi).trl i)).add (b i hi)

end Lin

end MHD
