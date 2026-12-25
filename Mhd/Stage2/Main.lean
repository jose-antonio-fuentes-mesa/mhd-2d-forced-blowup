/-
Section 8.4 of the paper: Proposition 8.7, the second stage.
-/
import Mhd.Stage2.FirstWave

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### More closure properties -/

section Closure

variable {I : Finset (ℕ × ℤ)} {e : ℕ × ℤ → ℤ} {A Z : Config k → Fm}

theorem WX.zero : WX I e (fun _ : Config k => 0) (fun _ => 0) where
  supA _ _ _ := rfl
  supZ _ _ _ := rfl
  perA _ _ := PerT.zero
  perZ _ _ := PerT.zero
  zA _ _ := SupZ.zero
  zZ _ _ := SupZ.zero
  clA _ := isO_zero_wt one1_nonneg
  clZ _ := isO_zero_wt one1_nonneg
  clM _ _ := (isO_zero_wt one1_nonneg).congr' fun C => by
    rw [Fm.co_zero, Config.nav, Config.av_zero, mul_zero]
  wA _ _ _ := rfl
  wZ _ _ := WaveF.zero
  vA := Eventually.of_forall fun _ _ => VanC.zero
  vZ := Eventually.of_forall fun _ _ _ => by
    rw [Fm.co_zero, Config.dl_zero_fn]; exact VanK.zero
  vN := Eventually.of_forall fun _ _ _ => VanK.zero

theorem WY.smul (h : WY I e A Z) (c : ℂ) :
    WY I e (fun C => Fm.io (const c) * A C) (fun C => Fm.io (const c) * Z C) where
  supA C i hi := by rw [Fm.co_io_mul, h.supA C i hi, mul_zero]
  supZ C i hi := by rw [Fm.co_io_mul, h.supZ C i hi, mul_zero]
  perA C i := by rw [Fm.co_io_mul]; exact (Slow.const _).perT.mul (h.perA C i)
  perZ C i := by rw [Fm.co_io_mul]; exact (Slow.const _).perT.mul (h.perZ C i)
  zA C i := by rw [Fm.co_io_mul]; exact (h.zA C i).mul_left _
  zZ C i := by rw [Fm.co_io_mul]; exact (h.zZ C i).mul_left _
  clA i hi := ((isO_numeral c).coef_mul (h.clA i hi) (by linarith)).congr' fun C => (Fm.co_io_mul _ _ _).symm
  clZ i hi := ((isO_numeral c).coef_mul (h.clZ i hi) (by linarith)).congr' fun C => (Fm.co_io_mul _ _ _).symm
  clM i hi := ((isO_numeral c).coef_mul (h.clM i hi) (by linarith)).congr' fun C => by
    rw [Fm.co_io_mul, Config.nav, Config.nav, Config.av_const_mul]; ring
  wA i hi := ((h.wA i hi).mul_left (isO_numeral c)).congr' fun C => (Fm.co_io_mul _ _ _).symm
  wZ i hi := ((h.wZ i hi).slow_mul (isO_numeral c) (fun _ => Slow.const _) (by linarith)).congr'
    fun C => (Fm.co_io_mul _ _ _).symm
  vA := by filter_upwards [h.vA] with C a i hi; rw [Fm.co_io_mul]; exact (a i hi).mul_left _
  vZ := by filter_upwards [h.vZ] with C a i hi; rw [Fm.co_io_mul]; exact (a i hi).mul_left _

end Closure

/-! ### The residual of the waves -/

/-- The residual, for the potential, of the components with `j ≥ 1` of the pair `X^b + X`. -/
def RwA (C : Config k) (Ab Zb : Prof) (A Z : Fm) : Fm :=
  linA C Ab Zb A Z + io (const ((1 / 2 : ℝ) : ℂ)) * C.SQA A Z A Z
/-- The residual, for the vorticity, of the components with `j ≥ 1` of the pair `X^b + X`. -/
def RwZ (C : Config k) (Ab Zb : Prof) (A Z : Fm) : Fm :=
  linZ C Ab Zb A Z + io (const ((1 / 2 : ℝ) : ℂ)) * C.SQZ A Z A Z

/-- The residual of a sum. -/
theorem Rw_add (C : Config k) {Ab Zb : Prof} {A Z A' Z' : Fm} (z : ∀ i, SupZ 1 (Z.co i)) (z' : ∀ i, SupZ 1 (Z'.co i)) :
    RwA C Ab Zb (A + A') (Z + Z') = RwA C Ab Zb A Z + linA C Ab Zb A' Z' +
      io (const ((1 / 2 : ℝ) : ℂ)) * C.SQA (A + A + A') (Z + Z + Z') A' Z' ∧
    RwZ C Ab Zb (A + A') (Z + Z') = RwZ C Ab Zb A Z + linZ C Ab Zb A' Z' +
      io (const ((1 / 2 : ℝ) : ℂ)) * C.SQZ (A + A + A') (Z + Z + Z') A' Z' := by
  have b1 := Config.BF_add (C := C) z z'
  have b2 := Config.BF_add (C := C) (X := Z + Z) (Y := Z') (fun i => (z i).add (z i)) z'
  have b3 := Config.BF_add (C := C) z z
  constructor
  · simp only [RwA, linA, Config.SQA, b1, b2, b3, map_add, Config.BrF_add_left, Config.BrF_add_right]
    ring
  · simp only [RwZ, linZ, Config.SQZ, b1, b2, b3, map_add, Config.LF_add, Config.BrF_add_left,
      Config.BrF_add_right]
    ring

/-- The residual is symmetric. -/
theorem SymF.rw {n : ℕ} {A0 A Z : Fam k 4 ℂ} (hS : Stage1 n A0 A Z) {C : Config k} {Aw Zw : Fm} (h : SymF Aw Zw)
    (z : ∀ i, SupZ 1 (Zw.co i)) (p : Config.PerF C.P Zw) :
    SymF (RwA C (A C) (Z C) Aw Zw) (RwZ C (A C) (Z C) Aw Zw) :=
  ((h.tr (C := C)).add ((baseSym hS C).sq h (fun i => (baseWX hS).zZ C i) z ((baseWX hS).perZ C) p)).add
    ((h.sq h z z p p).smul (1 / 2))

/-! ### The iteration -/

/-- **The conclusions of Proposition 8.7.** -/
structure Stage2 (n' : ℕ) (A Z : Fam k 4 ℂ) (I : Finset (ℕ × ℤ)) (Aw Zw : Config k → Fm) : Prop where
  pj : ∀ i ∈ I, PJ i
  bar : ∀ i ∈ I, barH i ∈ I
  cl : WX I (exX (-60)) Aw Zw
  near : WX I (exX (-64)) Aw (fun C => Zw C - ZW C)
  sym : ∀ᶠ C in ev k, SymF (Aw C) (Zw C)
  res : WY I (exY (-64 - n')) (fun C => RwA C (A C) (Z C) (Aw C) (Zw C)) (fun C => RwZ C (A C) (Z C) (Aw C) (Zw C))

theorem barH_sum {I I' : Finset (ℕ × ℤ)} (h : ∀ i ∈ I, barH i ∈ I) (h' : ∀ i ∈ I', barH i ∈ I') :
    ∀ i ∈ sumI I I', barH i ∈ sumI I I' := by
  intro m hm
  obtain ⟨i, hi, i', hi', rfl⟩ := mem_sumI hm
  rw [map_add]
  exact Finset.mem_image.2 ⟨(barH i, barH i'), Finset.mem_product.2 ⟨h i hi, h' i' hi'⟩, rfl⟩

theorem pj_sum {I I' : Finset (ℕ × ℤ)} (h : ∀ i ∈ I, PJ i) (h' : ∀ i ∈ I', PJ i) : ∀ i ∈ sumI I I', PJ i := by
  intro m hm
  obtain ⟨i, hi, i', hi', rfl⟩ := mem_sumI hm
  exact (h i hi).add (h' i' hi')

/-- The exponents (8.13) are compatible with the products. -/
theorem ea_add {j j' : ℕ} (h : 1 ≤ j) (h' : 1 ≤ j') : ea j + ea j' ≤ 56 + eb (j + j') := by
  have h1 : j + j' ≠ 1 := by omega
  rw [eb, ite_eq_right h1, ea, ea]
  by_cases o : Odd j <;> by_cases o' : Odd j'
  · have : ¬ Odd (j + j') := Nat.not_odd_iff_even.2 (o.add_odd o')
    rw [ite_eq_left o, ite_eq_left o', ite_eq_right this]; norm_num
  · have : Odd (j + j') := o.add_even (Nat.not_odd_iff_even.1 o')
    rw [ite_eq_left o, ite_eq_right o', ite_eq_left this]; norm_num
  · have : Odd (j + j') := (Nat.not_odd_iff_even.1 o).add_odd o'
    rw [ite_eq_right o, ite_eq_left o', ite_eq_left this]; norm_num
  · have : ¬ Odd (j + j') := Nat.not_odd_iff_even.2
      ((Nat.not_odd_iff_even.1 o).add (Nat.not_odd_iff_even.1 o'))
    rw [ite_eq_right o, ite_eq_right o', ite_eq_right this]; norm_num

theorem qexp_waves {I I' : Finset (ℕ × ℤ)} (h : ∀ i ∈ I, PJ i) (h' : ∀ i ∈ I', PJ i) {a a' b : ℤ}
    (hb : a + a' + 56 ≤ b) : QExp I I' (exX a) (exX a') (exY b) := by
  intro i hi i' hi'
  have h1 := ea_add (h i hi).1 (h' i' hi').1
  have e : exY b (i + i') = 200 + b + eb (i.1 + i'.1) := rfl
  constructor
  · intro _ _
    rw [e]; change a + ea i.1 + (a' + ea i'.1) - 1 ≤ _
    linarith
  · intro _
    rw [e]; change 200 + (a + ea i.1) + (a' + ea i'.1) ≤ _
    linarith

theorem pj_Iw : ∀ i ∈ Iw, PJ i := by
  intro i hi
  rcases mem_Iw.1 hi with rfl | rfl
  · exact ⟨le_rfl, by norm_num, by norm_num⟩
  · exact ⟨le_rfl, by norm_num, ⟨1, by norm_num⟩⟩

theorem bar_Iw : ∀ i ∈ Iw, barH i ∈ Iw := by
  intro i hi
  rcases mem_Iw.1 hi with rfl | rfl
  · exact mem_Iw.2 (Or.inr rfl)
  · refine mem_Iw.2 (Or.inl ?_)
    rw [barH_apply]; simp

section Iter

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ}

/-- The first approximation. -/
theorem stage2_zero (hS : Stage1 n A0 A Z) :
    Stage2 0 A Z (Iw ∪ sumI Iw Iw) (fun _ => 0) (fun C => ZW C) := by
  have e1 : ∀ i ∈ Iw, exX (-60) i = -28 := fun i hi => by
    rw [exX, (Iw_ne hi).2, ea, ite_eq_left odd_one]; norm_num
  have hw : WX Iw (exX (-60)) (fun _ : Config k => 0) (fun C => ZW C) := wx_ZW fun i hi => (e1 i hi).ge
  have hpj : ∀ i ∈ Iw ∪ sumI Iw Iw, PJ i := fun i hi =>
    (Finset.mem_union.1 hi).elim (pj_Iw i) (pj_sum pj_Iw pj_Iw i)
  have hbar : ∀ i ∈ Iw ∪ sumI Iw Iw, barH i ∈ Iw ∪ sumI Iw Iw := fun i hi =>
    (Finset.mem_union.1 hi).elim (fun h => Finset.mem_union_left _ (bar_Iw i h))
      fun h => Finset.mem_union_right _ (barH_sum bar_Iw bar_Iw i h)
  have z1 : ∀ C : Config k, C.nav 0 = 0 := fun C => by rw [Config.nav, Config.av_zero, mul_zero]
  -- the linear terms
  have r1 : WY Iw (exY (-64)) (fun C => 0 + linA C (A C) (Z C) 0 (ZW C)) (fun C => 0 + linZ C (A C) (Z C) 0 (ZW C)) := by
    refine lin_WY hS hw (SA := fun _ => 0) (SZ := fun _ => 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => PerT.zero) (fun _ _ => PerT.zero) (fun _ _ => SupZ.zero) (fun _ _ => SupZ.zero)
      (fun i hi h0 => absurd h0 (Iw_ne hi).1) (fun i h0 => ?_) (fun i h0 => ?_) (fun i h0 => ?_)
      (fun _ _ => Negl.zero) (fun i h0 => ?_) (Eventually.of_forall fun _ _ _ => VanC.zero)
      (Eventually.of_forall fun _ _ _ => VanK.zero) (Eventually.of_forall fun C i h0 => ?_)
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [Fm.co_zero, Config.trl_zero_fn, add_zero]
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [Fm.co_zero, ZW_zero' C h0, Config.trl_zero_fn, add_zero]
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [Fm.co_zero, ZW_zero' C h0, Config.trl_zero_fn, add_zero, z1]
    · refine ((ring_ZW hS i).up ?_).congr' fun C => by rw [Fm.co_zero, zero_add]
      have := eb_mem i.1
      rw [exY]; linarith
    · rw [ZW_zero' C h0]; exact VanK.zero
  -- the quadratic terms
  have r2 := (quad hw hw (qexp_waves pj_Iw pj_Iw (b := -64) (by norm_num))).smul ((1 / 2 : ℝ) : ℂ)
  refine ⟨hpj, hbar, hw.mono Finset.subset_union_left fun _ => le_rfl, ?_, sym_ZW, ?_⟩
  · have h : WX (Iw ∪ sumI Iw Iw) (exX (-64)) (fun _ : Config k => 0) (fun _ => 0) := WX.zero
    have e : (fun C : Config k => ZW C - ZW C) = fun _ => 0 := funext fun C => sub_self _
    rw [e]; exact h
  · refine (((r1.mono Finset.subset_union_left fun _ => le_rfl).add
      (r2.mono Finset.subset_union_right fun _ => le_rfl)).mono (Finset.Subset.refl _) fun i => ?_).congr
      (fun C => ?_) fun C => ?_
    · rw [exY, exY]; push_cast; linarith
    · rw [RwA, zero_add]
    · rw [RwZ, zero_add]

/-- The iterative step. -/
theorem stage2_succ (hS : Stage1 n A0 A Z) {m : ℕ} {I : Finset (ℕ × ℤ)} {Aw Zw : Config k → Fm}
    (h : Stage2 m A Z I Aw Zw) : ∃ I' Aw' Zw', Stage2 (m + 1) A Z I' Aw' Zw' := by
  have hsym : ∀ᶠ C in ev k, SymF (RwA C (A C) (Z C) (Aw C) (Zw C)) (RwZ C (A C) (Z C) (Aw C) (Zw C)) := by
    filter_upwards [h.sym] with C hC using hC.rw hS (h.cl.zZ C) (h.cl.perZ C)
  obtain ⟨A', Z', hx, hx', hl⟩ := exists_lin hS h.pj h.bar h.res hsym
  have hx64 : WX I (exX (-64)) A' Z' := hx.mono (Finset.Subset.refl _) fun i => by
    rw [exX, exX]
    have : (0 : ℤ) ≤ m := Nat.cast_nonneg _
    linarith
  have hx60 : WX I (exX (-60)) A' Z' := hx64.mono (Finset.Subset.refl _) fun i => by rw [exX, exX]; linarith
  have h2 := (h.cl.add h.cl).add hx60
  have r2 := (quad h2 hx (qexp_waves h.pj h.pj (b := -64 - m - 1) (by linarith))).smul ((1 / 2 : ℝ) : ℂ)
  have s1 : I ⊆ I ∪ sumI I I := Finset.subset_union_left
  refine ⟨I ∪ sumI I I, fun C => Aw C + A' C, fun C => Zw C + Z' C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (Finset.mem_union.1 hi).elim (h.pj i) (pj_sum h.pj h.pj i)
  · exact fun i hi => (Finset.mem_union.1 hi).elim (fun h' => Finset.mem_union_left _ (h.bar i h'))
      fun h' => Finset.mem_union_right _ (barH_sum h.bar h.bar i h')
  · exact (h.cl.add hx60).mono s1 fun _ => le_rfl
  · have h3 := (h.near.add hx64).mono s1 fun _ => le_rfl
    have e : (fun C => Zw C + Z' C - ZW C) = fun C => Zw C - ZW C + Z' C := funext fun C => by ring
    rw [e]; exact h3
  · filter_upwards [h.sym, hx'] with C a b using a.add b
  · refine (((hl.mono s1 fun _ => le_rfl).add (r2.mono Finset.subset_union_right fun _ => le_rfl)).mono
      (Finset.Subset.refl _) fun i => ?_).congr (fun C => ?_) fun C => ?_
    · rw [exY, exY]; push_cast; linarith
    · exact ((Rw_add C (h.cl.zZ C) (hx.zZ C)).1).symm
    · exact ((Rw_add C (h.cl.zZ C) (hx.zZ C)).2).symm

/-- **Proposition 8.7 (second stage).** -/
theorem exists_stage2 (hS : Stage1 n A0 A Z) (n' : ℕ) : ∃ I Aw Zw, Stage2 n' A Z I Aw Zw := by
  induction n' with
  | zero => exact ⟨_, _, _, stage2_zero hS⟩
  | succ m ih =>
    obtain ⟨I, Aw, Zw, h⟩ := ih
    exact stage2_succ hS h

end Iter

end MHD
