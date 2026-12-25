/-
Lemma 8.6 of the paper: the quadratic terms.
-/
import Mhd.Stage2.Pairs

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The set of the sums of the elements of two sets of indices. -/
def sumI (I I' : Finset (ℕ × ℤ)) : Finset (ℕ × ℤ) := (I ×ˢ I').image fun p => p.1 + p.2

theorem mem_sumI {I I' : Finset (ℕ × ℤ)} {m : ℕ × ℤ} (h : m ∈ sumI I I') :
    ∃ i ∈ I, ∃ i' ∈ I', i + i' = m := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
  exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, (Finset.mem_product.1 hp).2, rfl⟩

/-- Finite sums. -/
theorem isO_sum' {ι : Type*} {d : ℤ} (G : ι → Fam k 4 ℂ) (s : Finset ι)
    (h : ∀ p ∈ s, IsO F2 (G p) (Wt d one1)) : IsO F2 (fun C => ∑ p ∈ s, G p C) (Wt d one1) :=
  IsO.sum (by
    filter_upwards [one1_nonneg (k := k)] with C hC p hp
    exact mul_nonneg (Λz_pos C d).le (hC p hp)) h

theorem isO_co_pair {I I' : Finset (ℕ × ℤ)} {X Y : Config k → Fm} {f f' : ℕ × ℤ → ℤ} {d : ℤ} {m : ℕ × ℤ}
    (hX' : ∀ i, IsO F2 (fun C => (X C).co i) (Wt (f i) one1))
    (hY' : ∀ i, IsO F2 (fun C => (Y C).co i) (Wt (f' i) one1))
    (hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = m → f i + f' i' ≤ d) (p : (ℕ × ℤ) × ℕ × ℤ)
    (h1 : p.1 ∈ I) (h2 : p.2 ∈ I') (h3 : p.1 + p.2 = m) :
    IsO F2 (fun C => (X C).co p.1 * (Y C).co p.2) (Wt d one1) :=
  (hX' p.1).coef_mul (hY' p.2) (hd _ h1 _ h2 h3)

/-- The bound of a component of a product of families. -/
theorem isO_co_mul {I I' : Finset (ℕ × ℤ)} {X Y : Config k → Fm} {f f' : ℕ × ℤ → ℤ} {d : ℤ} {m : ℕ × ℤ}
    (hX : ∀ C, Fm.Sup I (X C)) (hY : ∀ C, Fm.Sup I' (Y C))
    (hX' : ∀ i, IsO F2 (fun C => (X C).co i) (Wt (f i) one1))
    (hY' : ∀ i, IsO F2 (fun C => (Y C).co i) (Wt (f' i) one1))
    (hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = m → f i + f' i' ≤ d) :
    IsO F2 (fun C => (X C * Y C).co m) (Wt d one1) := by
  have h1 : IsO F2 (fun C => ∑ p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m), (X C).co p.1 * (Y C).co p.2)
      (Wt d one1) :=
    isO_sum' (fun (p : (ℕ × ℤ) × ℕ × ℤ) (C : Config k) => (X C).co p.1 * (Y C).co p.2) _ (fun p hp => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
      obtain ⟨h4, h5⟩ := Finset.mem_product.1 h2
      exact isO_co_pair hX' hY' hd p h4 h5 h3)
  exact h1.congr' fun C => by rw [Fm.co_mul (hX C) (hY C), Finset.sum_filter]

section Quad

variable {I I' : Finset (ℕ × ℤ)} {e e' E : ℕ × ℤ → ℤ} {A Z A' Z' : Config k → Fm}

/-- The averages of the terms without error. -/
theorem isO_dQF {X Y : Config k → Fm} {f f' : ℕ × ℤ → ℤ} {j : ℕ} {d : ℤ} (hX : ∀ C, Fm.Sup I (X C))
    (hY : ∀ C, Fm.Sup I' (Y C)) (hX' : ∀ i c, IsO F2 (fun C => C.dl i.2 c ((X C).co i)) (Wt (f i) one1))
    (hY' : ∀ i c, IsO F2 (fun C => C.dl i.2 c ((Y C).co i)) (Wt (f' i) one1))
    (hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = (j, 0) → f i + f' i' ≤ d) :
    IsO F2 (fun C => C.dQF (X C) (Y C) j) (Wt d one1) := by
  have m : ∀ c c', IsO F2 (fun C => (C.Dd c (X C) * C.Dd c' (Y C)).co (j, 0)) (Wt d one1) := fun c c' =>
    isO_co_mul (fun C => C.Sup_Dd (hX C) c) (fun C => C.Sup_Dd (hY C) c') (fun i => hX' i c)
      (fun i => hY' i c') hd
  have g := fun a b : Fin 2 => (isO_gm (k := k) (s := 150) ev_J2_sub a b).ofReal (𝕜 := ℂ)
  have q : ∀ c i, IsO F2 (fun C => C.av ((C.QF c i (X C) (Y C)).co (j, 0))) (Wt d one1) := by
    intro c i
    refine IsO.av ?_ thInd_one
    have m1 : ∀ c', IsO F2 (fun C => ((C.Dd c (X C) * C.Dd c' (Y C)) + (C.Dd c (Y C) * C.Dd c' (X C))).co (j, 0))
        (Wt d one1) := fun c' => ((m c c').add (m c' c)).congr' fun C => by
      rw [Fm.co_add, mul_comm (C.Dd c (Y C))]
    refine (((g i 0).coef_mul (m1 0) (d := d) (by linarith)).add ((g i 1).coef_mul (m1 1) (d := d)
      (by linarith))).congr' fun C => ?_
    simp only [Config.QF, quadD, Fm.co_add, Fm.co_io_mul]
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  exact ((((q 0 0).pdz h1).pdz h2).add (((q 0 1).pdz h2).pdz h2)).sub (((q 1 0).pdz h1).pdz h1) |>.sub
    (((q 1 1).pdz h2).pdz h1)

/-- The fast errors. -/
theorem WX.isO_El (h : WX I e A Z) (i : ℕ × ℤ) :
    IsO F2 (fun C => C.El i.2 ((Z C).co i)) (Wt (e i - JJ k - 1) one1) := by
  by_cases hi : i.2 = 0
  · refine ((h.clZ i).Ef (s := 149) ev_J2_sub thInd_one).congr' fun C => ?_
    rw [Config.El, ite_eq_left hi]
  · exact ((h.wZ i hi).wd.El_wd hi).wd_one

theorem isO_dBF_aux (h : WX I e A Z) (h' : WX I' e' A' Z') {j : ℕ} {d : ℤ}
    (hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = (j, 0) → e i + e' i' ≤ d) (c : Fin 2) :
    IsO F2 (fun C : Config k => (C.Dd c (C.BF (Z C)) * C.ElF (Z' C)).co (j, 0)) (Wt (d - JJ k) one1) :=
  isO_co_mul (X := fun C : Config k => C.Dd c (C.BF (Z C))) (Y := fun C : Config k => C.ElF (Z' C))
    (f := e) (f' := fun i => e' i - JJ k - 1)
    (fun C => C.Sup_Dd (Config.Sup_BF (h.supZ C)) c) (fun C => (h'.supZ C).cmap _) (fun i => h.dlB i c)
    (fun i => h'.isO_El i) (fun i hi i' hi' hm => by
      linarith [hd i hi i' hi' hm])

theorem isO_dBF (h : WX I e A Z) (h' : WX I' e' A' Z') {j : ℕ} {d : ℤ}
    (hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = (j, 0) → e i + e' i' ≤ d) :
    IsO F2 (fun C => C.dBF (C.BF (Z C)) (C.ElF (Z' C)) j) (Wt (d - JJ k) one1) := by
  have m : ∀ c, IsO F2 (fun C => C.av ((C.Dd c (C.BF (Z C)) * C.ElF (Z' C)).co (j, 0))) (Wt (d - JJ k) one1) :=
    fun c => (isO_dBF_aux h h' hd c).av thInd_one
  exact ((m 0).pdz (i := 2) (by decide)).sub ((m 1).pdz (i := 1) (by decide))

/-- The averages of the quadratic terms. -/
theorem quad_av (h : WX I e A Z) (h' : WX I' e' A' Z') {j : ℕ} {d : ℤ}
    (hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = (j, 0) → e i + e' i' ≤ d)
    (zZ : ∀ C : Config k, SupZ 1 ((C.SQZ (A C) (Z C) (A' C) (Z' C)).co (j, 0))) :
    IsO F2 (fun C => C.nav ((C.SQZ (A C) (Z C) (A' C) (Z' C)).co (j, 0))) (Wt (d + 200) one1) := by
  have hq := qq_ge k
  have hJ' : (qq k : ℤ) * 6 ≤ JJ k := by
    rw [JJ_eq]; push_cast
    have : (0 : ℤ) ≤ (qq k : ℤ) * k := by positivity
    linarith
  have hd' : ∀ i ∈ I', ∀ i' ∈ I, i + i' = (j, 0) → e' i + e i' ≤ d := by
    intro i hi i' hi' hm
    rw [add_comm] at hm ⊢
    exact hd i' hi' i hi hm
  have q1 : IsO F2 (fun C : Config k => C.dQF (C.BF (Z C)) (C.BF (Z' C)) j) (Wt d one1) :=
    isO_dQF (X := fun C : Config k => C.BF (Z C)) (Y := fun C : Config k => C.BF (Z' C)) (f := e) (f' := e')
      (fun C => Config.Sup_BF (h.supZ C)) (fun C => Config.Sup_BF (h'.supZ C)) h.dlB h'.dlB hd
  have q2 : IsO F2 (fun C : Config k => C.dQF (A C) (A' C) j) (Wt d one1) :=
    isO_dQF h.supA h'.supA h.dlA h'.dlA hd
  have q3 := ((isO_dBF h h' hd).add (isO_dBF h' h hd')).ν_mul (d := d) (by omega)
  have q4 := ((isO_cutz (k := k) (J := J2) (s := 150) 1 (3 / 2)).ofReal (𝕜 := ℂ)).coef_mul
    ((q1.sub q2).sub q3) (d := d) (by linarith)
  have q5 := (isO_Γc (k := k) (𝓕 := F2)).coef_mul q4 (d := d + 200) (by linarith)
  refine q5.congr' fun C => ?_
  exact (Config.nav_SQZ (h.supZ C) (h'.supZ C) (h.perA C) (h.perZ C) (h'.perA C) (h'.perZ C) (h.zZ C)
    (h'.zZ C) j (zZ C)).symm

/-- The hypothesis on the exponents in Lemma 8.6. -/
def QExp (I I' : Finset (ℕ × ℤ)) (e e' E : ℕ × ℤ → ℤ) : Prop :=
  ∀ i ∈ I, ∀ i' ∈ I', (i.2 = 0 → i'.2 = 0 → e i + e' i' - 1 ≤ E (i + i')) ∧
    ((i.2 ≠ 0 ∨ i'.2 ≠ 0) → 200 + e i + e' i' ≤ E (i + i'))

theorem mem_pairs {m : ℕ × ℤ} {p : (ℕ × ℤ) × ℕ × ℤ} (hp : p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) :
    p.1 ∈ I ∧ p.2 ∈ I' ∧ p.1 + p.2 = m := by
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
  obtain ⟨h4, h5⟩ := Finset.mem_product.1 h2
  exact ⟨h4, h5, h3⟩

theorem QExp.zero (hE : QExp I I' e e' E) {m : ℕ × ℤ} {p : (ℕ × ℤ) × ℕ × ℤ}
    (hp : p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) (h1 : p.1.2 = 0) (h2 : p.2.2 = 0) :
    e p.1 + e' p.2 - 1 ≤ E m := by
  obtain ⟨p1, p2, p3⟩ := mem_pairs hp
  rw [← p3]; exact (hE _ p1 _ p2).1 h1 h2

theorem QExp.wave (hE : QExp I I' e e' E) {m : ℕ × ℤ} {p : (ℕ × ℤ) × ℕ × ℤ}
    (hp : p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) (h1 : p.1.2 ≠ 0 ∨ p.2.2 ≠ 0) :
    200 + e p.1 + e' p.2 ≤ E m := by
  obtain ⟨p1, p2, p3⟩ := mem_pairs hp
  rw [← p3]; exact (hE _ p1 _ p2).2 h1

theorem wave_of_ne {m : ℕ × ℤ} {p : (ℕ × ℤ) × ℕ × ℤ} (hp : p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m))
    (hm : m.2 ≠ 0) : p.1.2 ≠ 0 ∨ p.2.2 ≠ 0 := by
  obtain ⟨_, _, p3⟩ := mem_pairs hp
  refine not_and_or.1 fun hw => hm ?_
  rw [← p3]; change p.1.2 + p.2.2 = 0; rw [hw.1, hw.2, add_zero]

theorem isO_pair_tA (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) {m : ℕ × ℤ}
    {p : (ℕ × ℤ) × ℕ × ℤ} (hp : p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) :
    IsO F2 (fun C : Config k => const ((C.Γ : ℝ) : ℂ) * C.tA (A C) (Z C) (A' C) (Z' C) p) (Wt (E m) one1) := by
  by_cases hw : p.1.2 = 0 ∧ p.2.2 = 0
  · exact (tA_zero h h' hw.1 hw.2).up (hE.zero hp hw.1 hw.2)
  · exact ((tA_wave h h' (not_and_or.1 hw)).mul_left isO_Γc) _

theorem isO_pair_tZ (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) {m : ℕ × ℤ}
    {p : (ℕ × ℤ) × ℕ × ℤ} (hp : p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) :
    IsO F2 (fun C : Config k => const ((C.Γ : ℝ) : ℂ) * C.tZ (A C) (Z C) (A' C) (Z' C) p) (Wt (E m) one1) := by
  by_cases hw : p.1.2 = 0 ∧ p.2.2 = 0
  · exact (tZ_zero h h' hw.1 hw.2).up (hE.zero hp hw.1 hw.2)
  · exact (tZ_wave h h' (not_and_or.1 hw)).isO.up (hE.wave hp (not_and_or.1 hw))

theorem quad_eA (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) (m : ℕ × ℤ) :
    ∑ p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m), const ((C.Γ : ℝ) : ℂ) * C.tA (A C) (Z C) (A' C) (Z' C) p =
      (C.SQA (A C) (Z C) (A' C) (Z' C)).co m := by
  rw [Config.co_SQA (h.supA C) (h.supZ C) (h'.supA C) (h'.supZ C) m, Finset.mul_sum]

theorem quad_eZ (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) (m : ℕ × ℤ) :
    ∑ p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m), const ((C.Γ : ℝ) : ℂ) * C.tZ (A C) (Z C) (A' C) (Z' C) p =
      (C.SQZ (A C) (Z C) (A' C) (Z' C)).co m := by
  rw [Config.co_SQZ (h.supA C) (h.supZ C) (h'.supA C) (h'.supZ C) m, Finset.mul_sum]

theorem quad_clA (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) (m : ℕ × ℤ) :
    IsO F2 (fun C => (C.SQA (A C) (Z C) (A' C) (Z' C)).co m) (Wt (E m) one1) :=
  (isO_sum' (fun (p : (ℕ × ℤ) × ℕ × ℤ) (C : Config k) => const ((C.Γ : ℝ) : ℂ) *
    C.tA (A C) (Z C) (A' C) (Z' C) p) _ fun _ hp => isO_pair_tA h h' hE hp).congr' fun C => quad_eA h h' C m

theorem quad_clZ (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) (m : ℕ × ℤ) :
    IsO F2 (fun C => (C.SQZ (A C) (Z C) (A' C) (Z' C)).co m) (Wt (E m) one1) :=
  (isO_sum' (fun (p : (ℕ × ℤ) × ℕ × ℤ) (C : Config k) => const ((C.Γ : ℝ) : ℂ) *
    C.tZ (A C) (Z C) (A' C) (Z' C) p) _ fun _ hp => isO_pair_tZ h h' hE hp).congr' fun C => quad_eZ h h' C m

theorem quad_wA (h : WX I e A Z) (h' : WX I' e' A' Z') {m : ℕ × ℤ} (hm : m.2 ≠ 0) :
    Negl (fun C => (C.SQA (A C) (Z C) (A' C) (Z' C)).co m) :=
  (Negl.sum (F := fun (p : (ℕ × ℤ) × ℕ × ℤ) (C : Config k) => const ((C.Γ : ℝ) : ℂ) *
    C.tA (A C) (Z C) (A' C) (Z' C) p) (s := (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) fun _ hp =>
      (tA_wave h h' (wave_of_ne hp hm)).mul_left isO_Γc).congr' fun C => quad_eA h h' C m

theorem quad_wZ (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) {m : ℕ × ℤ} (hm : m.2 ≠ 0) :
    RingF (E m) (fun C => (C.SQZ (A C) (Z C) (A' C) (Z' C)).co m) :=
  (RingF.sum (F := fun (p : (ℕ × ℤ) × ℕ × ℤ) (C : Config k) => const ((C.Γ : ℝ) : ℂ) *
    C.tZ (A C) (Z C) (A' C) (Z' C) p) (t := (I ×ˢ I').filter (fun p => p.1 + p.2 = m)) fun _ hp =>
      (tZ_wave h h' (wave_of_ne hp hm)).up (hE.wave hp (wave_of_ne hp hm))).congr' fun C => quad_eZ h h' C m

theorem quad_zZ (h : WX I e A Z) (h' : WX I' e' A' Z') (C : Config k) (m : ℕ × ℤ) :
    SupZ 1 ((C.SQZ (A C) (Z C) (A' C) (Z' C)).co m) := by
  rw [← quad_eZ h h']; exact SupZ.sum fun p _ => (supZ_tZ h h' C).mul_left _

theorem quad_clM (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) {m : ℕ × ℤ} (hm : m.2 = 0) :
    IsO F2 (fun C => C.nav ((C.SQZ (A C) (Z C) (A' C) (Z' C)).co m)) (Wt (E m + 210) one1) := by
  obtain ⟨j, ℓ⟩ := m
  obtain rfl : ℓ = 0 := hm
  have hd : ∀ i ∈ I, ∀ i' ∈ I', i + i' = (j, 0) → e i + e' i' ≤ E (j, 0) + 1 := by
    intro i hi i' hi' hm
    obtain ⟨b1, b2⟩ := hE _ hi _ hi'
    rw [hm] at b1 b2
    by_cases hw : i.2 = 0 ∧ i'.2 = 0
    · linarith [b1 hw.1 hw.2]
    · linarith [b2 (not_and_or.1 hw)]
  exact (quad_av h h' hd fun C => quad_zZ h h' C _).up (by linarith)

/-- **Lemma 8.6 (quadratic terms).** -/
theorem quad (h : WX I e A Z) (h' : WX I' e' A' Z') (hE : QExp I I' e e' E) :
    WY (sumI I I') E (fun C => C.SQA (A C) (Z C) (A' C) (Z' C)) (fun C => C.SQZ (A C) (Z C) (A' C) (Z' C)) where
  supA C m hm := by
    rw [← quad_eA h h', Finset.filter_eq_empty_iff.2 fun p hp hpm => hm (Finset.mem_image.2 ⟨p, hp, hpm⟩),
      Finset.sum_empty]
  supZ C m hm := by
    rw [← quad_eZ h h', Finset.filter_eq_empty_iff.2 fun p hp hpm => hm (Finset.mem_image.2 ⟨p, hp, hpm⟩),
      Finset.sum_empty]
  perA C m := by
    rw [← quad_eA h h']; exact PerT.sum fun p _ => (Slow.const _).perT.mul (perT_tA h h' C)
  perZ C m := by
    rw [← quad_eZ h h']; exact PerT.sum fun p _ => (Slow.const _).perT.mul (perT_tZ h h' C)
  zA C m := by rw [← quad_eA h h']; exact SupZ.sum fun p _ => (supZ_tA h h' C).mul_left _
  zZ := quad_zZ h h'
  clA m _ := quad_clA h h' hE m
  clZ m _ := quad_clZ h h' hE m
  clM m hm := quad_clM h h' hE hm
  wA _ hm := quad_wA h h' hm
  wZ _ hm := quad_wZ h h' hE hm
  vA := by
    filter_upwards [vanC_tA h h'] with C a m _
    rw [← quad_eA h h']; exact VanC.sum fun p _ => (a p.1 p.2).mul_left _
  vZ := by
    filter_upwards [vanK_tZ h h'] with C a m _
    rw [← quad_eZ h h']; exact VanK.sum fun p _ => (a p.1 p.2).mul_left _

end Quad

end MHD
