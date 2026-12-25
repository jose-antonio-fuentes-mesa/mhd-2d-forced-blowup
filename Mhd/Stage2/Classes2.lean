/-
Section 8.4 of the paper: the classes `𝖷(a)` and `𝖸(a)` of pairs of families (Definition 8.5).
-/
import Mhd.Stage2.FamOps

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- **The class `𝖷`** (Definition 8.5), for a general index set `I` and general exponents `e`. It
contains the waves and also the base flow. -/
structure WX (I : Finset (ℕ × ℤ)) (e : ℕ × ℤ → ℤ) (A Z : Config k → Fm) : Prop where
  supA : ∀ C, Fm.Sup I (A C)
  supZ : ∀ C, Fm.Sup I (Z C)
  perA : ∀ C, Config.PerF C.P (A C)
  perZ : ∀ C, Config.PerF C.P (Z C)
  zA : ∀ C i, SupZ 1 ((A C).co i)
  zZ : ∀ C i, SupZ 1 ((Z C).co i)
  clA : ∀ i, IsO F2 (fun C => (A C).co i) (Wt (e i) one1)
  clZ : ∀ i, IsO F2 (fun C => (Z C).co i) (Wt (e i) one1)
  clM : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => C.nav ((Z C).co i)) (Wt (e i + 210) one1)
  wA : ∀ C, ∀ i : ℕ × ℤ, i.2 ≠ 0 → (A C).co i = 0
  wZ : ∀ i : ℕ × ℤ, i.2 ≠ 0 → WaveF (e i) (fun C => (Z C).co i)
  vA : ∀ᶠ C in ev k, ∀ i, VanC C ((A C).co i)
  vZ : ∀ᶠ C in ev k, ∀ i c, VanK C (C.dl i.2 c ((Z C).co i))
  vN : ∀ᶠ C in ev k, ∀ i : ℕ × ℤ, i ≠ 0 → VanK C ((Z C).co i)

/-- **The class `𝖸`** (Definition 8.5). -/
structure WY (I : Finset (ℕ × ℤ)) (E : ℕ × ℤ → ℤ) (SA SZ : Config k → Fm) : Prop where
  supA : ∀ C, Fm.Sup I (SA C)
  supZ : ∀ C, Fm.Sup I (SZ C)
  perA : ∀ C, Config.PerF C.P (SA C)
  perZ : ∀ C, Config.PerF C.P (SZ C)
  zA : ∀ C i, SupZ 1 ((SA C).co i)
  zZ : ∀ C i, SupZ 1 ((SZ C).co i)
  clA : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => (SA C).co i) (Wt (E i) one1)
  clZ : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => (SZ C).co i) (Wt (E i) one1)
  clM : ∀ i : ℕ × ℤ, i.2 = 0 → IsO F2 (fun C => C.nav ((SZ C).co i)) (Wt (E i + 210) one1)
  wA : ∀ i : ℕ × ℤ, i.2 ≠ 0 → Negl (fun C => (SA C).co i)
  wZ : ∀ i : ℕ × ℤ, i.2 ≠ 0 → RingF (E i) (fun C => (SZ C).co i)
  vA : ∀ᶠ C in ev k, ∀ i : ℕ × ℤ, i.2 = 0 → VanC C ((SA C).co i)
  vZ : ∀ᶠ C in ev k, ∀ i : ℕ × ℤ, i.2 = 0 → VanK C ((SZ C).co i)


section Closure

variable {I I' : Finset (ℕ × ℤ)} {e e' : ℕ × ℤ → ℤ} {A Z A' Z' : Config k → Fm}

theorem WX.mono (h : WX I e A Z) (hI : I ⊆ I') (he : ∀ i, e i ≤ e' i) : WX I' e' A Z where
  supA C := (h.supA C).mono hI
  supZ C := (h.supZ C).mono hI
  perA := h.perA
  perZ := h.perZ
  zA := h.zA
  zZ := h.zZ
  clA i := (h.clA i).up (he i)
  clZ i := (h.clZ i).up (he i)
  clM i hi := (h.clM i hi).up (by linarith [he i])
  wA := h.wA
  wZ i hi := (h.wZ i hi).up (he i)
  vA := h.vA
  vZ := h.vZ
  vN := h.vN

theorem WX.add (h : WX I e A Z) (h' : WX I e A' Z') : WX I e (fun C => A C + A' C) (fun C => Z C + Z' C) where
  supA C := (h.supA C).add (h'.supA C)
  supZ C := (h.supZ C).add (h'.supZ C)
  perA C := (h.perA C).add (h'.perA C)
  perZ C := (h.perZ C).add (h'.perZ C)
  zA C i := (h.zA C i).add (h'.zA C i)
  zZ C i := (h.zZ C i).add (h'.zZ C i)
  clA i := (h.clA i).add (h'.clA i)
  clZ i := (h.clZ i).add (h'.clZ i)
  clM i hi := ((h.clM i hi).add (h'.clM i hi)).congr' fun C => by rw [Fm.co_add, nav_add']
  wA C i hi := by rw [Fm.co_add, h.wA C i hi, h'.wA C i hi, add_zero]
  wZ i hi := (h.wZ i hi).add (h'.wZ i hi)
  vA := by filter_upwards [h.vA, h'.vA] with C a b i using (a i).add (b i)
  vZ := by
    filter_upwards [h.vZ, h'.vZ] with C a b i c
    rw [Fm.co_add, Config.dl_add]; exact (a i c).add (b i c)
  vN := by filter_upwards [h.vN, h'.vN] with C a b i hi; rw [Fm.co_add]; exact (a i hi).add (b i hi)

/-- Multiplication by a constant. -/
theorem WX.smul (h : WX I e A Z) (c : ℂ) :
    WX I e (fun C => Fm.io (const c) * A C) (fun C => Fm.io (const c) * Z C) where
  supA C i hi := by rw [Fm.co_io_mul, h.supA C i hi, mul_zero]
  supZ C i hi := by rw [Fm.co_io_mul, h.supZ C i hi, mul_zero]
  perA C i := by rw [Fm.co_io_mul]; exact (Slow.const _).perT.mul (h.perA C i)
  perZ C i := by rw [Fm.co_io_mul]; exact (Slow.const _).perT.mul (h.perZ C i)
  zA C i := by rw [Fm.co_io_mul]; exact (h.zA C i).mul_left _
  zZ C i := by rw [Fm.co_io_mul]; exact (h.zZ C i).mul_left _
  clA i := ((isO_numeral c).coef_mul (h.clA i) (by linarith)).congr' fun C => (Fm.co_io_mul _ _ _).symm
  clZ i := ((isO_numeral c).coef_mul (h.clZ i) (by linarith)).congr' fun C => (Fm.co_io_mul _ _ _).symm
  clM i hi := ((isO_numeral c).coef_mul (h.clM i hi) (by linarith)).congr' fun C => by
    rw [Fm.co_io_mul, Config.nav, Config.nav, Config.av_const_mul]; ring
  wA C i hi := by rw [Fm.co_io_mul, h.wA C i hi, mul_zero]
  wZ i hi := ((h.wZ i hi).const_mul c).congr' fun C => (Fm.co_io_mul _ _ _).symm
  vA := by filter_upwards [h.vA] with C a i; rw [Fm.co_io_mul]; exact (a i).mul_left _
  vZ := by
    filter_upwards [h.vZ] with C a i c'
    have e : C.dl i.2 c' ((Fm.io (const c) * Z C).co i) = const c * C.dl i.2 c' ((Z C).co i) := by
      rw [Fm.co_io_mul, Config.dl_eq, Config.dl_eq, Config.dd_eq, Config.dd_eq]
      simp only [pd_mul, pd_const]; ring
    rw [e]; exact (a i c').mul_left _
  vN := by filter_upwards [h.vN] with C a i hi; rw [Fm.co_io_mul]; exact (a i hi).mul_left _

theorem WY.mono (h : WY I e A Z) (hI : I ⊆ I') (he : ∀ i, e i ≤ e' i) : WY I' e' A Z where
  supA C := (h.supA C).mono hI
  supZ C := (h.supZ C).mono hI
  perA := h.perA
  perZ := h.perZ
  zA := h.zA
  zZ := h.zZ
  clA i hi := (h.clA i hi).up (he i)
  clZ i hi := (h.clZ i hi).up (he i)
  clM i hi := (h.clM i hi).up (by linarith [he i])
  wA := h.wA
  wZ i hi := (h.wZ i hi).up (he i)
  vA := h.vA
  vZ := h.vZ

theorem WY.add (h : WY I e A Z) (h' : WY I e A' Z') : WY I e (fun C => A C + A' C) (fun C => Z C + Z' C) where
  supA C := (h.supA C).add (h'.supA C)
  supZ C := (h.supZ C).add (h'.supZ C)
  perA C := (h.perA C).add (h'.perA C)
  perZ C := (h.perZ C).add (h'.perZ C)
  zA C i := (h.zA C i).add (h'.zA C i)
  zZ C i := (h.zZ C i).add (h'.zZ C i)
  clA i hi := (h.clA i hi).add (h'.clA i hi)
  clZ i hi := (h.clZ i hi).add (h'.clZ i hi)
  clM i hi := ((h.clM i hi).add (h'.clM i hi)).congr' fun C => by rw [Fm.co_add, nav_add']
  wA i hi := (h.wA i hi).add (h'.wA i hi)
  wZ i hi := (h.wZ i hi).add (h'.wZ i hi)
  vA := by filter_upwards [h.vA, h'.vA] with C a b i hi using (a i hi).add (b i hi)
  vZ := by filter_upwards [h.vZ, h'.vZ] with C a b i hi using (a i hi).add (b i hi)

theorem WY.congr (h : WY I e A Z) (hA : ∀ C, A C = A' C) (hZ : ∀ C, Z C = Z' C) : WY I e A' Z' := by
  rw [← funext hA, ← funext hZ]; exact h

end Closure

/-! ### The size of the stream functions -/

theorem wle_one_mul_one {𝓕 : Frame k 4} : WLe 𝓕 (fun C p => (one1 : Weight k 4) C p * one1 C p) one1 :=
  .of_le (Eventually.of_forall fun _ _ _ => (mul_one _).le)

section Facts

variable {I : Finset (ℕ × ℤ)} {e : ℕ × ℤ → ℤ} {A Z : Config k → Fm}

/-- (8.14): `d_c^ℓ 𝓑^ℓ Z_{jℓ}` has the size of `Z_{jℓ}`. -/
theorem WX.dlB (h : WX I e A Z) (i : ℕ × ℤ) (c : Fin 2) :
    IsO F2 (fun C => C.dl i.2 c (C.Bl i.2 ((Z C).co i))) (Wt (e i) one1) := by
  have hq := qq_ge k
  by_cases hi : i.2 = 0
  · have h1 := ((h.clZ i).NS (s := 149) ev_J2_sub thInd_one).dd (s := 149) ev_J2_sub c
    have h2 := (((h.clM i hi).Sl (s := 150) ev_J2_sub timeW_one fun C => (h.zZ C i).nav).pdz
      (zi_ne_zero c)).νinv_mul (d := e i) (by omega)
    refine (h1.add h2).congr' fun C => ?_
    rw [hi, Config.dl_wave0, Config.Bl, ite_eq_left rfl, Config.Bo, map_add,
      Config.dd_slow (Config.slow_Sl _)]
  · exact ((((h.wZ i hi).wd).Bl_wd hi).dl i.2 c).wd_one

theorem WX.dlB_wd (h : WX I e A Z) {i : ℕ × ℤ} (hi : i.2 ≠ 0) (c : Fin 2) :
    IsO F2 (fun C => C.dl i.2 c (C.Bl i.2 ((Z C).co i))) (Wt (e i) wd) :=
  (((h.wZ i hi).wd).Bl_wd hi).dl i.2 c

theorem IsO.lpl {F : Fam k 4 ℂ} {a : ℤ} (h : IsO F2 F (Wt a one1)) (ℓ : ℤ) :
    IsO F2 (fun C => C.lpl ℓ (F C)) (Wt a one1) := by
  have g := fun a b : Fin 2 => (isO_gm (k := k) (s := 150) ev_J2_sub a b).ofReal (𝕜 := ℂ)
  have e2 : (const (2 : ℂ) : Prof) = 2 := map_ofNat const 2
  refine ((((g 0 0).coef_mul ((h.dl ℓ 0).dl ℓ 0) (by linarith)).add
    (((isO_numeral (2 : ℂ)).coef_mul (g 0 1) (d := 0) (by norm_num)).coef_mul ((h.dl ℓ 1).dl ℓ 0)
      (by linarith))).add ((g 1 1).coef_mul ((h.dl ℓ 1).dl ℓ 1) (by linarith))).congr' fun C => ?_
  rw [e2, Config.lpl]

/-- The bracket of a stream function without wave and a function without wave gains `ν⁻¹`. -/
theorem WX.brkB (h : WX I e A Z) {i : ℕ × ℤ} (hi : i.2 = 0) {K : Fam k 4 ℂ} {b : ℤ}
    (hK : IsO F2 K (Wt b one1)) :
    IsO F2 (fun C => C.brk (C.Bo ((Z C).co i)) (K C)) (Wt (e i + b - 201) one1) := by
  have hq := qq_ge k
  have h1 := ((h.clZ i).NS (s := 149) ev_J2_sub thInd_one).brk (s := 149) ev_J2_sub hK
    (ς'' := one1) wle_one_mul_one (d := e i + b - 201) (by omega)
  have h2 := ((h.clM i hi).Sl (s := 150) ev_J2_sub timeW_one fun C => (h.zZ C i).nav).brk (s := 149)
    ev_J2_sub hK (ς'' := one1) wle_one_mul_one (d := e i + b - 201) (by omega)
  refine (h1.add h2).congr' fun C => ?_
  rw [Config.Bo, Config.brk_add_left]

end Facts

end MHD
