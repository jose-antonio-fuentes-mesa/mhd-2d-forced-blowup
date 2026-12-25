/-
Lemma 8.6 of the paper: the contribution of one pair of components to the quadratic terms.
-/
import Mhd.Stage2.Classes2

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

section Brl

variable {C : Config k} {F K : Prof} {ℓ ℓ' : ℤ}

theorem PerT.brl {P : ℝ} (h : PerT P F) (h' : PerT P K) : PerT P (C.brl ℓ ℓ' F K) :=
  ((h.dl ℓ 0).mul (h'.dl ℓ' 1)).sub ((h.dl ℓ 1).mul (h'.dl ℓ' 0))
theorem SupZ.brl_left {R : ℝ} (h : SupZ R F) : SupZ R (C.brl ℓ ℓ' F K) :=
  ((h.dl ℓ 0).mul_right _).sub ((h.dl ℓ 1).mul_right _)
theorem SupZ.brl_right {R : ℝ} (h : SupZ R K) : SupZ R (C.brl ℓ ℓ' F K) :=
  ((h.dl ℓ' 1).mul_left _).sub ((h.dl ℓ' 0).mul_left _)
theorem VanC.brl_left (h : VanC C F) : VanC C (C.brl ℓ ℓ' F K) :=
  ((h.dl ℓ 0).mul_right _).sub ((h.dl ℓ 1).mul_right _)
theorem VanC.brl_right (h : VanC C K) : VanC C (C.brl ℓ ℓ' F K) :=
  ((h.dl ℓ' 1).mul_left _).sub ((h.dl ℓ' 0).mul_left _)
theorem vanK_brl_left (h : ∀ c, VanK C (C.dl ℓ c F)) : VanK C (C.brl ℓ ℓ' F K) :=
  ((h 0).mul_right _).sub ((h 1).mul_right _)
theorem vanK_brl_right (h : ∀ c, VanK C (C.dl ℓ' c K)) : VanK C (C.brl ℓ ℓ' F K) :=
  ((h 1).mul_left _).sub ((h 0).mul_left _)

theorem brl_zero_left : C.brl ℓ ℓ' 0 K = 0 := by rw [Config.brl]; simp [Config.dl_zero_fn]
theorem brl_zero_right : C.brl ℓ ℓ' F 0 = 0 := by rw [Config.brl]; simp [Config.dl_zero_fn]
theorem brl_00 : C.brl 0 0 F K = C.brk F K := by
  rw [Config.brl, Config.brk_eq]; simp only [Config.dl_wave0]
theorem brk_swap : C.brk F K = -C.brk K F := by rw [Config.brk_eq, Config.brk_eq]; ring

end Brl

theorem isO_brl {F K : Fam k 4 ℂ} {ℓ ℓ' : ℤ} {a b : ℤ} {ς : Weight k 4}
    (h : ∀ c, IsO F2 (fun C => C.dl ℓ c (F C)) (Wt a ς)) (h' : ∀ c, IsO F2 (fun C => C.dl ℓ' c (K C)) (Wt b one1)) :
    IsO F2 (fun C => C.brl ℓ ℓ' (F C) (K C)) (Wt (a + b) ς) :=
  (((h' 1).coef_mul (h 0) (d := a + b) (by linarith)).sub ((h' 0).coef_mul (h 1) (d := a + b)
    (by linarith))).congr' fun C => by rw [Config.brl]; ring

theorem isO_brl' {F K : Fam k 4 ℂ} {ℓ ℓ' : ℤ} {a b : ℤ} {ς : Weight k 4}
    (h : ∀ c, IsO F2 (fun C => C.dl ℓ c (F C)) (Wt a one1)) (h' : ∀ c, IsO F2 (fun C => C.dl ℓ' c (K C)) (Wt b ς)) :
    IsO F2 (fun C => C.brl ℓ ℓ' (F C) (K C)) (Wt (a + b) ς) :=
  (((h 0).coef_mul (h' 1) (d := a + b) (by linarith)).sub ((h 1).coef_mul (h' 0) (d := a + b)
    (by linarith))).congr' fun C => by rw [Config.brl]

section Pair

variable {I I' : Finset (ℕ × ℤ)} {e e' : ℕ × ℤ → ℤ} {A Z A' Z' : Config k → Fm} {i i' : ℕ × ℤ}

/-- Two components without wave: the terms of the potential. -/
theorem tA_zero (h : WX I e A Z) (h' : WX I' e' A' Z') (hi : i.2 = 0) (hi' : i'.2 = 0) :
    IsO F2 (fun C => const ((C.Γ : ℝ) : ℂ) * C.tA (A C) (Z C) (A' C) (Z' C) (i, i'))
      (Wt (e i + e' i' - 1) one1) := by
  have h1 := (h.brkB hi (h'.clA i')).add ((h'.brkB hi' (h.clA i)).of_eq (b := e i + e' i' - 201) (by ring))
  refine (isO_Γc.coef_mul h1 (by linarith)).congr' fun C => ?_
  rw [Config.tA, hi, hi', brl_00, brl_00, brk_swap (F := (A C).co i)]
  simp only [Config.Bl, ite_eq_left]
  ring

/-- Two components without wave: the terms of the vorticity. -/
theorem tZ_zero (h : WX I e A Z) (h' : WX I' e' A' Z') (hi : i.2 = 0) (hi' : i'.2 = 0) :
    IsO F2 (fun C => const ((C.Γ : ℝ) : ℂ) * C.tZ (A C) (Z C) (A' C) (Z' C) (i, i'))
      (Wt (e i + e' i' - 1) one1) := by
  have hq := qq_ge k
  have h1 := (h.brkB hi (h'.clZ i')).add ((h'.brkB hi' (h.clZ i)).of_eq (b := e i + e' i' - 201) (by ring))
  have h2 := (h.clA i).brk (s := 149) ev_J2_sub ((h'.clA i').lp (s := 149) ev_J2_sub) (ς'' := one1)
    wle_one_mul_one (d := e i + e' i' - 201) (by omega)
  have h3 := (h'.clA i').brk (s := 149) ev_J2_sub ((h.clA i).lp (s := 149) ev_J2_sub) (ς'' := one1)
    wle_one_mul_one (d := e i + e' i' - 201) (by omega)
  refine (isO_Γc.coef_mul ((h1.sub h2).sub h3) (by linarith)).congr' fun C => ?_
  rw [Config.tZ, hi, hi', brl_00, brl_00, brl_00, brl_00, brk_swap (F := (Z C).co i),
    brk_swap (F := C.lpl 0 ((A C).co i)), Config.lpl_wave0, Config.lpl_wave0]
  simp only [Config.Bl, ite_eq_left]
  ring

theorem WX.dlA (h : WX I e A Z) (i : ℕ × ℤ) (c : Fin 2) : IsO F2 (fun C => C.dl i.2 c ((A C).co i))
    (Wt (e i) one1) := (h.clA i).dl _ _
theorem WX.dlZ (h : WX I e A Z) (i : ℕ × ℤ) (c : Fin 2) : IsO F2 (fun C => C.dl i.2 c ((Z C).co i))
    (Wt (e i) one1) := (h.clZ i).dl _ _

/-- A pair with a wave: the terms of the potential are negligible. -/
theorem tA_wave (h : WX I e A Z) (h' : WX I' e' A' Z') (hw : i.2 ≠ 0 ∨ i'.2 ≠ 0) :
    Negl (fun C => C.tA (A C) (Z C) (A' C) (Z' C) (i, i')) := by
  -- products of a stream function with wave and a potential without wave
  have key : ∀ {I I' : Finset (ℕ × ℤ)} {e e' : ℕ × ℤ → ℤ} {A Z A' Z' : Config k → Fm} {i i' : ℕ × ℤ},
      WX I e A Z → WX I' e' A' Z' → i.2 ≠ 0 →
      Negl (fun C => C.brl i.2 i'.2 (C.Bl i.2 ((Z C).co i)) ((A' C).co i')) := by
    intro I I' e e' A Z A' Z' i i' h h' hi
    have m : ∀ c c', Negl (fun C => C.dl i'.2 c' ((A' C).co i') * C.dl i.2 c (C.Bl i.2 ((Z C).co i))) :=
      fun c c' => negl_core (h'.dlA i' c') (fun C => (h'.perA C i').dl _ _)
        (by filter_upwards [h'.vA] with C a using (a i').dl _ _) (h.dlB_wd hi c)
        fun C => (((h.wZ i hi).supZ C).Bl hi).dl _ _
    exact ((m 0 1).sub (m 1 0)).congr' fun C => by rw [Config.brl]; ring
  by_cases hi : i.2 = 0
  · have hi' : i'.2 ≠ 0 := by rcases hw with a | a; exacts [absurd hi a, a]
    refine (key (i := i') (i' := i) h' h hi').congr' fun C => ?_
    rw [Config.tA, h'.wA C i' hi', brl_zero_right, zero_sub, Config.brl, Config.brl]; ring
  · refine (key (i := i) (i' := i') h h' hi).congr' fun C => ?_
    rw [Config.tA, h.wA C i hi, brl_zero_left, sub_zero]

/-- A pair with a wave: the terms of the vorticity are supported in the rings. -/
theorem tZ_wave (h : WX I e A Z) (h' : WX I' e' A' Z') (hw : i.2 ≠ 0 ∨ i'.2 ≠ 0) :
    RingF (200 + e i + e' i') (fun C => const ((C.Γ : ℝ) : ℂ) * C.tZ (A C) (Z C) (A' C) (Z' C) (i, i')) := by
  have h1 : RingF (e i + e' i') (fun C => C.brl i.2 i'.2 (C.Bl i.2 ((Z C).co i)) ((Z' C).co i') -
      C.brl i.2 i'.2 ((Z C).co i) (C.Bl i'.2 ((Z' C).co i'))) := by
    have o1 : IsO F2 (fun C => C.brl i.2 i'.2 (C.Bl i.2 ((Z C).co i)) ((Z' C).co i')) (Wt (e i + e' i') wd) := by
      by_cases hi : i.2 = 0
      · have hi' : i'.2 ≠ 0 := by rcases hw with a | a; exacts [absurd hi a, a]
        exact isO_brl' (h.dlB i) fun c => ((h'.wZ i' hi').wd).dl _ _
      · exact isO_brl (h.dlB_wd hi) (h'.dlZ i')
    have o2 : IsO F2 (fun C => C.brl i.2 i'.2 ((Z C).co i) (C.Bl i'.2 ((Z' C).co i'))) (Wt (e i + e' i') wd) := by
      by_cases hi : i.2 = 0
      · have hi' : i'.2 ≠ 0 := by rcases hw with a | a; exacts [absurd hi a, a]
        exact isO_brl' (h.dlZ i) (h'.dlB_wd hi')
      · exact isO_brl (fun c => ((h.wZ i hi).wd).dl _ _) (h'.dlB i')
    refine ringF_of (o1.sub o2) (fun C => (((h.perZ C i).Bl _).brl (h'.perZ C i')).sub
      ((h.perZ C i).brl ((h'.perZ C i').Bl _))) (fun C => ?_) ?_
    · by_cases hi : i.2 = 0
      · have hi' : i'.2 ≠ 0 := by rcases hw with a | a; exacts [absurd hi a, a]
        have z := (h'.wZ i' hi').supZ C
        exact z.brl_right.sub (z.Bl hi').brl_right
      · have z := (h.wZ i hi).supZ C
        exact (z.Bl hi).brl_left.sub z.brl_left
    · filter_upwards [h.vZ, h'.vZ] with C a b using (vanK_brl_right (b i')).sub (vanK_brl_left (a i))
  refine (h1.slow_mul isO_Γc (fun C => Slow.const _) (by linarith)).congr' fun C => ?_
  have h2 : C.brl i.2 i'.2 ((A C).co i) (C.lpl i'.2 ((A' C).co i')) = 0 ∧
      C.brl i.2 i'.2 (C.lpl i.2 ((A C).co i)) ((A' C).co i') = 0 := by
    have hl : ∀ ℓ, C.lpl ℓ 0 = 0 := fun ℓ => by simp [Config.lpl, Config.dl_zero_fn]
    by_cases hi : i.2 = 0
    · have hi' : i'.2 ≠ 0 := by rcases hw with a | a; exacts [absurd hi a, a]
      rw [h'.wA C i' hi', hl, brl_zero_right, brl_zero_right]; exact ⟨rfl, rfl⟩
    · rw [h.wA C i hi, hl, brl_zero_left, brl_zero_left]; exact ⟨rfl, rfl⟩
  rw [Config.tZ, h2.1, h2.2, sub_zero, sub_zero]

theorem perT_tA (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) :
    PerT C.P (C.tA (A C) (Z C) (A' C) (Z' C) (i, i')) :=
  (((h.perZ C i).Bl _).brl (h'.perA C i')).sub ((h.perA C i).brl ((h'.perZ C i').Bl _))
theorem perT_tZ (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) :
    PerT C.P (C.tZ (A C) (Z C) (A' C) (Z' C) (i, i')) :=
  ((((h.perZ C i).Bl _).brl (h'.perZ C i')).sub ((h.perZ C i).brl ((h'.perZ C i').Bl _))).sub
    (((h.perA C i).brl ((h'.perA C i').lpl _)).sub (((h.perA C i).lpl _).brl (h'.perA C i')))
theorem supZ_tA (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) :
    SupZ 1 (C.tA (A C) (Z C) (A' C) (Z' C) (i, i')) := (h'.zA C i').brl_right.sub (h.zA C i).brl_left
theorem supZ_tZ (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) :
    SupZ 1 (C.tZ (A C) (Z C) (A' C) (Z' C) (i, i')) :=
  ((h'.zZ C i').brl_right.sub (h.zZ C i).brl_left).sub ((h.zA C i).brl_left.sub (h'.zA C i').brl_right)
theorem vanC_tA (h : WX I e A Z) (h' : WX I' e' A' Z') :
    ∀ᶠ C in ev k, ∀ i i', VanC C (C.tA (A C) (Z C) (A' C) (Z' C) (i, i')) := by
  filter_upwards [h.vA, h'.vA] with C a b i i' using (b i').brl_right.sub (a i).brl_left
theorem vanK_tZ (h : WX I e A Z) (h' : WX I' e' A' Z') :
    ∀ᶠ C in ev k, ∀ i i', VanK C (C.tZ (A C) (Z C) (A' C) (Z' C) (i, i')) := by
  filter_upwards [h.vA, h'.vA, h.vZ, h'.vZ] with C a b c d i i'
  exact ((vanK_brl_right (d i')).sub (vanK_brl_left (c i))).sub
    ((a i).brl_left.toK.sub (b i').brl_right.toK)

end Pair

end MHD
