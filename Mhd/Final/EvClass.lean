/-
Section 9.1 of the paper: the size of the pull-back of the function represented by a family; fast and slow
terms.
-/
import Mhd.Final.Layer

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem J2_le (C : Config k) : ∀ t ∈ J2 C, t ≤ C.tf := fun _ ht => ht.2.le

section Pow

variable {n : ℕ} {𝓕 : Frame k n} {F : Fam k n ℂ}

theorem IsO.pow0 (h : IsO 𝓕 F (Wt 0 one1)) (m : ℕ) : IsO 𝓕 (fun C => F C ^ m) (Wt 0 one1) := by
  induction m with
  | zero => exact isO_one.congr' fun C => (pow_zero _).symm
  | succ m ih => exact (ih.coef_mul h (d := 0) (by norm_num)).congr' fun C => (pow_succ _ _).symm

end Pow

theorem sh_time (C : Config k) (f : SF ℝ ℝ) : C.sh (rc (lift 0 f)) = ofReal (lift 0 f) := rfl

/-- Finite sums in the variables `(t, x)`. -/
theorem isO_sum3 {ι : Type*} {J : Config k → Set ℝ} {c : ℕ} {d : ℤ} (G : ι → Fam k 3 ℂ) (s : Finset ι)
    (h : ∀ p ∈ s, IsO (fr3 J c) (G p) (Wt d one1)) : IsO (fr3 J c) (fun C => ∑ p ∈ s, G p C) (Wt d one1) :=
  IsO.sum (Eventually.of_forall fun C p _ => by rw [Wt_one]; exact (Λz_pos C d).le) h

/-! ### Fast terms -/

section Fast

variable {I : Finset (ℕ × ℤ)} {X : Config k → Fm} {a : ℤ}

theorem isO_sh_w (m : ℕ) : IsO (fr3 J2 185) (fun C : Config k => C.sh (C.wP ^ m)) (Wt 0 one1) :=
  (((isO_wT J2_le).ofReal (𝕜 := ℂ)).pow0 m).congr' fun C => by rw [map_pow]; rfl

theorem le_qq : 185 ≤ qq k := by have := qq_ge k; omega

/-- The pull-back of the function represented by a family. -/
theorem isO_sh_Ev (hX : ∀ C, Fm.Sup I (X C)) (h : ∀ i, IsO F2 (fun C => (X C).co i) (Wt a one1)) :
    IsO (fr3 J2 (qq k)) (fun C => C.sh (C.Ev C.wP (X C))) (Wt a one1) := by
  refine (isO_sum3 (fun i C => C.sh ((X C).co i) * (C.sh (C.wP ^ i.1) * C.sh (C.Eph i.2))) I fun i _ => ?_).congr'
    fun C => ?_
  · have h1 := (h i).sh ev_J2_sub (le_trans (by norm_num) (le_qq (k := k)))
    have h2 := ((isO_sh_w (k := k) i.1).mono3 le_qq).coef_mul (isO_sh_Eph (k := k) ev_J2_sub i.2) (d := 0) (by norm_num)
    exact h1.mul_coef h2 (by linarith)
  · rw [Config.Ev_eq (hX C), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]

theorem isO_sh_EvD (hX : ∀ C, Fm.Sup I (X C)) (h : ∀ i, IsO F2 (fun C => (X C).co i) (Wt a one1)) :
    IsO (fr3 J2 (qq k)) (fun C => C.sh (C.EvD C.wP (X C))) (Wt a one1) := by
  refine (isO_sum3 (fun i C => C.sh ((X C).co i) * (const ((i.1 : ℝ) : ℂ) * C.sh (C.wP ^ (i.1 - 1)) *
    C.sh (C.Eph i.2))) I fun i _ => ?_).congr' fun C => ?_
  · have h1 := (h i).sh ev_J2_sub (le_trans (by norm_num) (le_qq (k := k)))
    have h2 := (((isO_numeral ((i.1 : ℝ) : ℂ)).coef_mul ((isO_sh_w (k := k) (i.1 - 1)).mono3 le_qq)
      (d := 0) (by norm_num))).coef_mul (isO_sh_Eph (k := k) ev_J2_sub i.2) (d := 0) (by norm_num)
    exact h1.mul_coef h2 (by linarith)
  · rw [Config.EvD_eq (hX C), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_mul, C.sh_const]

/-- The terms with `η_w'` are smaller than any power of `Λ`. -/
theorem isO_sh_wD_EvD (hX : ∀ C, Fm.Sup I (X C)) (h : ∀ i, IsO F2 (fun C => (X C).co i) (Wt a one1)) (d : ℤ) :
    IsO (fr3 J2 (qq k)) (fun C => C.sh (rc (lift 0 C.wD) * C.EvD C.wP (X C))) (Wt d one1) :=
  ((((isO_wD (J := J2) (d - a)).ofReal (𝕜 := ℂ)).mono3 le_qq).coef_mul (isO_sh_EvD hX h) (by linarith)).congr'
    fun C => by rw [map_mul, sh_time]

end Fast

/-! ### The operators `𝓣_{jℓ}` -/

theorem isO_jgr {𝓕 : Frame k 4} (j : ℕ) :
    IsO 𝓕 (fun C : Config k => (const (((j : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) : Prof)) (Wt 185 one1) := by
  have key : IsO 𝓕 (fun C : Config k => (const (((j : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) : Prof))
      (Wt ((185 : ℕ) : ℤ) one1) := by
    refine isO_const_wt ⟨1, ?_⟩
    filter_upwards [ev_gr_le (k := k), ev_const_le_L (k := k) j] with C h1 h2
    have hg : C.gr = C.hr * C.Γ := rfl
    have hg0 := C.gr_pos
    rw [← hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one, ← C.pw_z]
    have : C.gr ≤ C.pw 185 := by linarith
    have := C.L_pos
    gcongr
  exact key.of_eq (by norm_num)

theorem IsO.trl {F : Fam k 4 ℂ} {a : ℤ} (h : IsO F2 F (Wt a one1)) (i : ℕ × ℤ) :
    IsO F2 (fun C => C.trl i (F C)) (Wt (a + 185) one1) := by
  have h1 := h.tr (s := 149) ev_J2_sub (d := a + 185) (by push_cast; linarith)
  have h2 := (((isO_ik (𝓕 := F2) i.2).coef_mul ((isO_νe1 (k := k) (s := 149) ev_J2_sub).ofReal (𝕜 := ℂ))
    (d := 185) (by norm_num))).coef_mul h (d := a + 185) (by linarith)
  have h3 := (isO_jgr (k := k) (𝓕 := F2) i.1).coef_mul h (d := a + 185) (by linarith)
  refine ((h1.add h3).add h2).congr' fun C => ?_
  rw [C.trl_eq]; ring

/-! ### Slow terms -/

/-- Families of functions that do not depend on `θ`, without waves. -/
structure SlowF (I : Finset (ℕ × ℤ)) (a : ℤ) (X : Config k → Fm) : Prop where
  sup : ∀ C, Fm.Sup I (X C)
  wave : ∀ C, ∀ i : ℕ × ℤ, i.2 ≠ 0 → (X C).co i = 0
  slow : ∀ C i, Slow ((X C).co i)
  cl : ∀ i, IsO F2 (fun C => (X C).co i) (Wt a one1)

section SlowTerms

variable {I I' : Finset (ℕ × ℤ)} {X Y : Config k → Fm} {a b : ℤ}

theorem slow_zero : Slow (0 : Prof) := map_zero _
theorem Slow.addf {F G : Prof} (h : Slow F) (h' : Slow G) : Slow (F + G) := h.add h'

theorem SlowF.up (h : SlowF I a X) (hab : a ≤ b) : SlowF I b X := ⟨h.sup, h.wave, h.slow, fun i => (h.cl i).up hab⟩

theorem SlowF.sh_Ev (h : SlowF I a X) : IsO (fr3 J2 185) (fun C => C.sh (C.Ev C.wP (X C))) (Wt a one1) := by
  refine (isO_sum3 (fun i C => C.sh ((X C).co i) * C.sh (C.wP ^ i.1)) I fun i _ => ?_).congr' fun C => ?_
  · exact ((h.cl i).sh_slow ev_J2_sub (by norm_num) (by norm_num) fun C => h.slow C i).mul_coef
      (isO_sh_w i.1) (by linarith)
  · rw [Config.Ev_eq (h.sup C), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.2 = 0
    · rw [hi, C.Eph_zero, mul_one, map_mul]
    · rw [h.wave C i hi]; simp

theorem SlowF.sh_EvD (h : SlowF I a X) : IsO (fr3 J2 185) (fun C => C.sh (C.EvD C.wP (X C))) (Wt a one1) := by
  refine (isO_sum3 (fun i C => C.sh ((X C).co i) * (const ((i.1 : ℝ) : ℂ) * C.sh (C.wP ^ (i.1 - 1)))) I
    fun i _ => ?_).congr' fun C => ?_
  · exact ((h.cl i).sh_slow ev_J2_sub (by norm_num) (by norm_num) fun C => h.slow C i).mul_coef
      ((isO_numeral ((i.1 : ℝ) : ℂ)).coef_mul (isO_sh_w (i.1 - 1)) (d := 0) (by norm_num)) (by linarith)
  · rw [Config.EvD_eq (h.sup C), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.2 = 0
    · rw [hi, C.Eph_zero, mul_one, map_mul, map_mul, C.sh_const]
    · rw [h.wave C i hi]; simp

theorem SlowF.sh_wD (h : SlowF I a X) (d : ℤ) :
    IsO (fr3 J2 185) (fun C => C.sh (rc (lift 0 C.wD) * C.EvD C.wP (X C))) (Wt d one1) :=
  (((isO_wD (J := J2) (d - a)).ofReal (𝕜 := ℂ)).coef_mul h.sh_EvD (by linarith)).congr'
    fun C => by rw [map_mul, sh_time]

theorem SlowF.tr (h : SlowF I a X) : SlowF I (a + 185) (fun C => C.Tr (X C)) where
  sup C := (h.sup C).der
  wave C i hi := by rw [Config.co_Tr, h.wave C i hi, Config.trl_zero_fn]
  slow C i := by
    rw [Config.co_Tr]
    by_cases hi : i.2 = 0
    · have e : (const (C.ik i.2) : Prof) = 0 := by rw [hi, Config.ik]; simp
      rw [C.trl_eq, e, zero_mul, add_zero]
      exact (h.slow C i).tr.add ((Slow.const _).mul (h.slow C i))
    · rw [h.wave C i hi, Config.trl_zero_fn]; exact slow_zero
  cl i := (h.cl i).trl i

theorem SlowF.add (h : SlowF I a X) (h' : SlowF I' a Y) : SlowF (I ∪ I') a (fun C => X C + Y C) where
  sup C := ((h.sup C).mono Finset.subset_union_left).add ((h'.sup C).mono Finset.subset_union_right)
  wave C i hi := by rw [Fm.co_add, h.wave C i hi, h'.wave C i hi, add_zero]
  slow C i := (h.slow C i).add (h'.slow C i)
  cl i := (h.cl i).add (h'.cl i)

theorem SlowF.const_mul (h : SlowF I a X) {c : Config k → ℂ} {d e : ℤ}
    (hc : IsO F2 (fun C => (const (c C) : Prof)) (Wt d one1)) (hd : d + a ≤ e) :
    SlowF I e (fun C => io (const (c C)) * X C) where
  sup C i hi := by rw [Fm.co_io_mul, h.sup C i hi, mul_zero]
  wave C i hi := by rw [Fm.co_io_mul, h.wave C i hi, mul_zero]
  slow C i := by rw [Fm.co_io_mul]; exact (Slow.const _).mul (h.slow C i)
  cl i := (hc.coef_mul (h.cl i) hd).congr' fun C => (Fm.co_io_mul _ _ _).symm

/-- The bracket of slow families gains `ν⁻²`. -/
theorem SlowF.brk (h : SlowF I a X) (h' : SlowF I' b Y) :
    SlowF (sumI I I') (a + b - 2 * (qq k : ℤ) + 2) (fun C => C.BrF (X C) (Y C)) := by
  have hq := qq_ge k
  -- the terms of the sum
  have tz : ∀ C : Config k, ∀ p : (ℕ × ℤ) × ℕ × ℤ, (p.1.2 ≠ 0 ∨ p.2.2 ≠ 0) → C.brl p.1.2 p.2.2 ((X C).co p.1) ((Y C).co p.2) = 0 := by
    intro C p hp
    rcases hp with hp | hp
    · rw [h.wave C _ hp, brl_zero_left]
    · rw [h'.wave C _ hp, brl_zero_right]
  have ts : ∀ C : Config k, ∀ p : (ℕ × ℤ) × ℕ × ℤ, Slow (C.brl p.1.2 p.2.2 ((X C).co p.1) ((Y C).co p.2)) := by
    intro C p
    by_cases hp : p.1.2 = 0 ∧ p.2.2 = 0
    · rw [hp.1, hp.2, brl_00]; exact (h.slow C _).brk (h'.slow C _)
    · rw [tz C p (not_and_or.1 hp)]; exact slow_zero
  have tc : ∀ p : (ℕ × ℤ) × ℕ × ℤ, IsO F2 (fun C => C.brl p.1.2 p.2.2 ((X C).co p.1) ((Y C).co p.2))
      (Wt (a + b - 2 * (qq k : ℤ) + 2) one1) := by
    intro p
    by_cases hp : p.1.2 = 0 ∧ p.2.2 = 0
    · have d1 : ∀ c, IsO F2 (fun C => C.dd c ((X C).co p.1)) (Wt (a + 1 - qq k) one1) := fun c =>
        (((h.cl p.1).pdz (zi_ne_zero c)).νinv_mul le_rfl).congr' fun C => (C.dd_slow (h.slow C _) c).symm
      have d2 : ∀ c, IsO F2 (fun C => C.dd c ((Y C).co p.2)) (Wt (b + 1 - qq k) one1) := fun c =>
        (((h'.cl p.2).pdz (zi_ne_zero c)).νinv_mul le_rfl).congr' fun C => (C.dd_slow (h'.slow C _) c).symm
      refine (((d1 0).coef_mul (d2 1) (d := a + b - 2 * (qq k : ℤ) + 2) (by linarith)).sub
        ((d1 1).coef_mul (d2 0) (d := a + b - 2 * (qq k : ℤ) + 2) (by linarith))).congr' fun C => ?_
      rw [hp.1, hp.2, brl_00, Config.brk_eq]
    · exact (isO_zero_wt one1_nonneg).congr' fun C => (tz C p (not_and_or.1 hp)).symm
  have e : ∀ (C : Config k) (m : ℕ × ℤ), (C.BrF (X C) (Y C)).co m = ∑ p ∈ (I ×ˢ I').filter (fun p => p.1 + p.2 = m),
      C.brl p.1.2 p.2.2 ((X C).co p.1) ((Y C).co p.2) := fun C m => Config.co_BrF' (h.sup C) (h'.sup C) m
  refine ⟨fun C m hm => ?_, fun C m hm => ?_, fun C m => ?_, fun m => ?_⟩
  · rw [e, Finset.filter_eq_empty_iff.2 fun p hp hpm => hm (Finset.mem_image.2 ⟨p, hp, hpm⟩), Finset.sum_empty]
  · rw [e]; exact Finset.sum_eq_zero fun p hp => tz C p (wave_of_ne hp hm)
  · rw [e]
    have : ∀ s : Finset ((ℕ × ℤ) × ℕ × ℤ), Slow (∑ p ∈ s, C.brl p.1.2 p.2.2 ((X C).co p.1) ((Y C).co p.2)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using slow_zero
      | insert p s hp ih => rw [Finset.sum_insert hp]; exact (ts C p).add ih
    exact this _
  · exact (isO_sum' (fun (p : (ℕ × ℤ) × ℕ × ℤ) (C : Config k) =>
      C.brl p.1.2 p.2.2 ((X C).co p.1) ((Y C).co p.2)) _ fun p _ => tc p).congr' fun C => (e C m).symm

end SlowTerms

end MHD
