/-
The proof of Proposition 8.7 of the paper: the correction of a residual.
-/
import Mhd.Stage2.Good

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

theorem nav_tr {C : Config k} {F : Prof} (h : PerT C.P F) : C.nav (C.tr F) = C.tr (C.nav F) := by
  have h3 : pd 3 (C.nav F) = 0 := Config.slow_nav h
  have e : ∀ i : Fin 4, pd i (C.nav F) = C.nav (pd i F) := fun i => by
    have h2 : (const ((C.ν : ℝ) : ℂ) ^ 2 : Prof) = const (((C.ν : ℝ) : ℂ) ^ 2) := (map_pow _ _ _).symm
    rw [Config.nav, Config.nav, h2, pd_mul, pd_const, mul_zero, add_zero, Config.pd_av]
  rw [Config.tr_eq C (C.nav F), h3, mul_zero, add_zero, e, e, e, Config.tr_eq, Config.nav, Config.nav, Config.nav,
    Config.nav, Config.av_add, Config.av_add, Config.av_add, Config.av_slow_mul (Config.slow_vh 0),
    Config.av_slow_mul (Config.slow_vh 1), Config.av_slow_mul Config.slow_νe, Config.av_pd3 h]
  ring

theorem Config.LZl_zero (C : Config k) (Zb : Prof) (i : ℕ × ℤ) : C.LZl Zb i 0 = 0 := by
  rw [LZl, trl_zero_fn, Bl_zero]; simp only [dl_zero_fn]; ring

/-! ### Families given by their components -/

/-- The family with components `f i`, `i ∈ I`. -/
def build (I : Finset (ℕ × ℤ)) (f : ℕ × ℤ → Prof) : Fm := ∑ i ∈ I, sg i (f i)

theorem co_build (I : Finset (ℕ × ℤ)) (f : ℕ × ℤ → Prof) (m : ℕ × ℤ) :
    (build I f).co m = if m ∈ I then f m else 0 := by
  classical
  rw [build, co_sum]
  simp only [co_sg]
  rw [Finset.sum_ite_eq']

/-- The factor `-(jhΓ)⁻¹`. -/
def lam (C : Config k) (j : ℕ) : ℝ := -(j * (C.hr * C.Γ))⁻¹

theorem lam_mul (C : Config k) {j : ℕ} (hj : 1 ≤ j) : (j : ℝ) * (C.hr * C.Γ) * lam C j = -1 := by
  have h1 : (0 : ℝ) < j := by exact_mod_cast hj
  have := mul_pos h1 (mul_pos C.hr_pos C.Γ_pos)
  rw [lam, mul_neg, mul_inv_cancel₀ this.ne']

theorem hrΓ_eq (C : Config k) : C.hr * C.Γ = C.k0 * C.Λ ^ 184 := by
  have e0 : C.Λ ^ 200 = C.Λ ^ 16 * C.Λ ^ 184 := pow_add C.Λ 16 184
  have e1 : C.Λ ^ 16 ≠ 0 := (pow_pos C.Λ_pos 16).ne'
  rw [Config.hr, C.μ_eq, C.Γ_eq, e0]
  generalize C.Λ ^ 184 = y
  generalize C.Λ ^ 16 = x at e1 ⊢
  field_simp

theorem abs_lam_le (C : Config k) {j : ℕ} (hj : 1 ≤ j) (hC : kmin⁻¹ ≤ C.L) :
    |lam C j| ≤ C.L * (C.Λ ^ 184)⁻¹ := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk := (k0_mem C).1
  have hkm := kmin_pos
  have hp : 0 < C.hr * C.Γ := mul_pos C.hr_pos C.Γ_pos
  have e := hrΓ_eq C
  generalize C.Λ ^ 184 = y at e ⊢
  have hz : 0 < y := (mul_pos_iff_of_pos_left C.k0_pos).1 (e ▸ hp)
  rw [lam, abs_neg, abs_inv, abs_of_pos (by positivity)]
  calc (j * (C.hr * C.Γ))⁻¹ ≤ (1 * (C.hr * C.Γ))⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    _ = C.k0⁻¹ * y⁻¹ := by rw [one_mul, e, mul_inv]
    _ ≤ kmin⁻¹ * y⁻¹ := by
        have := inv_pos.2 hz
        gcongr
    _ ≤ _ := by
        have := inv_pos.2 hz
        gcongr

theorem isO_lam {j : ℕ} (hj : 1 ≤ j) :
    IsO F2 (fun C : Config k => (const ((lam C j : ℝ) : ℂ) : Prof)) (Wt (-184) one1) := by
  have key : IsO F2 (fun C : Config k => (const ((lam C j : ℝ) : ℂ) : Prof)) (Wt (-((184 : ℕ) : ℤ)) one1) := by
    refine isO_const_wt ⟨1, ?_⟩
    filter_upwards [ev_const_le_L (k := k) kmin⁻¹] with C hC
    rw [← C.inv_pow_eq 184, pow_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lam_le C hj hC
  exact key.of_eq (by norm_num)

section Step

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ}

/-- For the components without wave the terms `jhΓ X'` cancel the source. -/
theorem trl_lam (C : Config k) {i : ℕ × ℤ} (h0 : i.2 = 0) (hj : 1 ≤ i.1) (S : Prof) :
    S + C.trl i (const ((lam C i.1 : ℝ) : ℂ) * S) = C.tr (const ((lam C i.1 : ℝ) : ℂ) * S) := by
  have e1 : (const (C.ik i.2) : Prof) = 0 := by rw [h0, Config.ik]; simp
  have e2 : (const (((i.1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) : Prof) * const ((lam C i.1 : ℝ) : ℂ) = -1 := by
    rw [← map_mul, ← Complex.ofReal_mul, lam_mul C hj]
    simp
  rw [Config.trl_eq, e1]
  linear_combination S * e2

/-- **The correction of a residual** (one step in the proof of Proposition 8.7). -/
theorem exists_lin (hS : Stage1 n A0 A Z) {a : ℤ} {I : Finset (ℕ × ℤ)} (hI : ∀ i ∈ I, PJ i)
    (hb : ∀ i ∈ I, barH i ∈ I) {SA SZ : Config k → Fm} (h : WY I (exY a) SA SZ)
    (hsym : ∀ᶠ C in ev k, SymF (SA C) (SZ C)) :
    ∃ A' Z' : Config k → Fm, WX I (exX a) A' Z' ∧ (∀ᶠ C in ev k, SymF (A' C) (Z' C)) ∧
      WY I (exY (a - 1)) (fun C => SA C + linA C (A C) (Z C) (A' C) (Z' C))
        (fun C => SZ C + linZ C (A C) (Z C) (A' C) (Z' C)) := by
  classical
  -- the waves with `ℓ > 0`
  have hex : ∀ i : ℕ × ℤ, ∃ ξ : Fam k 4 ℂ, i ∈ I → 0 < i.2 → (WaveF (exX a i) ξ ∧
      (∀ C, SF.conj (rfl4 (ξ C)) = ξ C) ∧
      RingF (exY (a - 1) i) (fun C => (SZ C).co i + C.LZl (Z C) i (ξ C))) := by
    intro i
    by_cases hi : i ∈ I ∧ 0 < i.2
    · obtain ⟨j, ℓ'⟩ := i
      obtain ⟨ℓ, rfl⟩ := Int.eq_ofNat_of_zero_le hi.2.le
      have hℓ : 1 ≤ ℓ := by have := hi.2; change (0 : ℤ) < (ℓ : ℤ) at this; omega
      obtain ⟨ξ, h1, h2, h3⟩ := exists_good hS hℓ (hI _ hi.1) (h.wZ (j, (ℓ : ℤ)) (ne_of_gt hi.2)) (by
        filter_upwards [hsym] with C hC
        rw [(hC.coZ _).2, (hC.coZ _).1, barH_barH])
      exact ⟨ξ, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose ξ hξ using hex
  set A' : Config k → Fm := fun C => build I fun i =>
    if i.2 = 0 then const ((lam C i.1 : ℝ) : ℂ) * (SA C).co i else 0 with hA'
  set Z' : Config k → Fm := fun C => build I fun i =>
    if i.2 = 0 then const ((lam C i.1 : ℝ) : ℂ) * (SZ C).co i else
      if 0 < i.2 then ξ i C else SF.conj (ξ (barH i) C) with hZ'
  -- the components
  have cA0 : ∀ C (i : ℕ × ℤ), i.2 = 0 → (A' C).co i = const ((lam C i.1 : ℝ) : ℂ) * (SA C).co i := fun C i h0 => by
    rw [hA', co_build]
    split_ifs with h1
    · rfl
    · rw [h.supA C i h1, mul_zero]
  have cA1 : ∀ C (i : ℕ × ℤ), i.2 ≠ 0 → (A' C).co i = 0 := fun C i h0 => by
    rw [hA', co_build, ite_eq_right h0, ite_self]
  have cZ0 : ∀ C (i : ℕ × ℤ), i.2 = 0 → (Z' C).co i = const ((lam C i.1 : ℝ) : ℂ) * (SZ C).co i := fun C i h0 => by
    rw [hZ', co_build]
    split_ifs with h1
    · rfl
    · rw [h.supZ C i h1, mul_zero]
  have cZ1 : ∀ C, ∀ i ∈ I, 0 < i.2 → (Z' C).co i = ξ i C := fun C i h1 h0 => by
    rw [hZ', co_build, ite_eq_left h1, ite_eq_right (ne_of_gt h0), ite_eq_left h0]
  have cZ2 : ∀ C, ∀ i ∈ I, i.2 < 0 → (Z' C).co i = SF.conj (ξ (barH i) C) := fun C i h1 h0 => by
    rw [hZ', co_build, ite_eq_left h1, ite_eq_right (ne_of_lt h0), ite_eq_right (not_lt.2 h0.le)]
  have cZ3 : ∀ C, ∀ i ∉ I, (Z' C).co i = 0 := fun C i h1 => by rw [hZ', co_build, ite_eq_right h1]
  have cA3 : ∀ C, ∀ i ∉ I, (A' C).co i = 0 := fun C i h1 => by rw [hA', co_build, ite_eq_right h1]
  have bar2 : ∀ i : ℕ × ℤ, (barH i).2 = -i.2 := fun _ => rfl
  have bar0 : ∀ i : ℕ × ℤ, i.2 = 0 → barH i = i := fun i h0 => by rw [barH_apply, h0, neg_zero, ← h0]
  have hc : ∀ {P : ℝ} (c : ℂ), PerT P (const c : Prof) := fun c => (Slow.const _).perT
  -- the waves
  have wv : ∀ i : ℕ × ℤ, i.2 ≠ 0 → WaveF (exX a i) (fun C => (Z' C).co i) := fun i h0 => by
    by_cases h1 : i ∈ I
    · rcases lt_or_gt_of_ne h0 with h2 | h2
      · exact ((hξ (barH i) (hb i h1) (by rw [bar2]; linarith)).1.conj).congr' fun C => (cZ2 C i h1 h2).symm
      · exact (hξ i h1 h2).1.congr' fun C => (cZ1 C i h1 h2).symm
    · exact WaveF.zero.congr' fun C => (cZ3 C i h1).symm
  -- the size of the components without wave
  have sz : ∀ {F : Fam k 4 ℂ} (i : ℕ × ℤ) (b : ℤ), i.2 = 0 → i ∈ I → IsO F2 F (Wt (exY a i + b) one1) →
      IsO F2 (fun C => const ((lam C i.1 : ℝ) : ℂ) * F C) (Wt (exX a i + b) one1) := by
    intro F i b h0 h1 hF
    refine (isO_lam (hI i h1).1).coef_mul hF ?_
    obtain ⟨e1, e2⟩ := (hI i h1).zero h0
    rw [exX, exY, e1, e2]; linarith
  have hlow : ∀ i ∈ I, i.2 = 0 → exX a i + 150 ≤ exY (a - 1) i := fun i h1 h0 => by
    obtain ⟨e1, e2⟩ := (hI i h1).zero h0
    rw [exX, exY, e1, e2]; linarith
  have hx : WX I (exX a) A' Z' := by
    refine ⟨fun C i hi => cA3 C i hi, fun C i hi => cZ3 C i hi, fun C i => ?_, fun C i => ?_, fun C i => ?_,
      fun C i => ?_, fun i => ?_, fun i => ?_, fun i h0 => ?_, cA1, wv, ?_, ?_, ?_⟩
    · by_cases h0 : i.2 = 0
      · rw [cA0 C i h0]; exact (hc _).mul (h.perA C i)
      · rw [cA1 C i h0]; exact PerT.zero
    · by_cases h0 : i.2 = 0
      · rw [cZ0 C i h0]; exact (hc _).mul (h.perZ C i)
      · exact (wv i h0).perT C
    · by_cases h0 : i.2 = 0
      · rw [cA0 C i h0]; exact (h.zA C i).mul_left _
      · rw [cA1 C i h0]; exact SupZ.zero
    · by_cases h0 : i.2 = 0
      · rw [cZ0 C i h0]; exact (h.zZ C i).mul_left _
      · exact ((wv i h0).supZ C).mono (by norm_num)
    · by_cases h0 : i.2 = 0
      · by_cases h1 : i ∈ I
        · exact ((sz i 0 h0 h1 ((h.clA i h0).of_eq (by ring))).of_eq (by ring)).congr' fun C => (cA0 C i h0).symm
        · exact (isO_zero_wt one1_nonneg).congr' fun C => (cA3 C i h1).symm
      · exact (isO_zero_wt one1_nonneg).congr' fun C => (cA1 C i h0).symm
    · by_cases h0 : i.2 = 0
      · by_cases h1 : i ∈ I
        · exact ((sz i 0 h0 h1 ((h.clZ i h0).of_eq (by ring))).of_eq (by ring)).congr' fun C => (cZ0 C i h0).symm
        · exact (isO_zero_wt one1_nonneg).congr' fun C => (cZ3 C i h1).symm
      · exact (wv i h0).isO
    · by_cases h1 : i ∈ I
      · refine (sz i 210 h0 h1 (h.clM i h0)).congr' fun C => ?_
        rw [cZ0 C i h0, Config.nav, Config.nav, Config.av_const_mul]; ring
      · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
        rw [cZ3 C i h1, Config.nav, Config.av_zero, mul_zero]
    · filter_upwards [h.vA] with C hC i
      by_cases h0 : i.2 = 0
      · rw [cA0 C i h0]; exact (hC i h0).mul_left _
      · rw [cA1 C i h0]; exact VanC.zero
    · have hfin : ∀ᶠ C in ev k, ∀ i ∈ I, i.2 ≠ 0 → VanK C ((Z' C).co i) := by
        rw [Finset.eventually_all]
        intro i _
        by_cases h0 : i.2 = 0
        · exact Eventually.of_forall fun C h1 => absurd h0 h1
        · filter_upwards [(wv i h0).vanK] with C hC _ using hC
      filter_upwards [h.vZ, hfin] with C hC hw i c
      by_cases h0 : i.2 = 0
      · rw [cZ0 C i h0]; exact ((hC i h0).mul_left _).dl _ _
      · by_cases h1 : i ∈ I
        · exact (hw i h1 h0).dl _ _
        · rw [cZ3 C i h1, Config.dl_zero_fn]; exact VanK.zero
    · have hfin : ∀ᶠ C in ev k, ∀ i ∈ I, i.2 ≠ 0 → VanK C ((Z' C).co i) := by
        rw [Finset.eventually_all]
        intro i _
        by_cases h0 : i.2 = 0
        · exact Eventually.of_forall fun C h1 => absurd h0 h1
        · filter_upwards [(wv i h0).vanK] with C hC _ using hC
      filter_upwards [h.vZ, hfin] with C hC hw i _
      by_cases h0 : i.2 = 0
      · rw [cZ0 C i h0]; exact (hC i h0).mul_left _
      · by_cases h1 : i ∈ I
        · exact hw i h1 h0
        · rw [cZ3 C i h1]; exact VanK.zero
  have hx' : ∀ᶠ C in ev k, SymF (A' C) (Z' C) := by
    filter_upwards [hsym] with C hC
    have er : ∀ c : ℝ, rfl4 (const (c : ℂ) : Prof) = const (c : ℂ) := fun _ => rfl
    refine SymF.mk_co (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · by_cases h0 : i.2 = 0
      · have h1 := (hC.coA i).1
        rw [bar0 i h0] at h1 ⊢
        rw [cA0 C i h0, map_mul, conj_constR, h1]
      · rw [cA1 C i h0, cA1 C (barH i) (by rw [bar2]; exact neg_ne_zero.2 h0), map_zero]
    · by_cases h0 : i.2 = 0
      · have h1 := (hC.coZ i).1
        rw [bar0 i h0] at h1 ⊢
        rw [cZ0 C i h0, map_mul, conj_constR, h1]
      · by_cases h1 : i ∈ I
        · rcases lt_or_gt_of_ne h0 with h2 | h2
          · rw [cZ2 C i h1 h2, cZ1 C _ (hb i h1) (by rw [bar2]; linarith), conj_conj']
          · rw [cZ1 C i h1 h2, cZ2 C _ (hb i h1) (by rw [bar2]; linarith), barH_barH]
        · rw [cZ3 C i h1, cZ3 C (barH i) (fun h2 => h1 (by have := hb _ h2; rwa [barH_barH] at this)), map_zero]
    · by_cases h0 : i.2 = 0
      · have h1 := (hC.coA i).2
        rw [bar0 i h0] at h1 ⊢
        rw [cA0 C i h0, map_mul, er, h1]; ring
      · rw [cA1 C i h0, cA1 C (barH i) (by rw [bar2]; exact neg_ne_zero.2 h0), map_zero, neg_zero]
    · by_cases h0 : i.2 = 0
      · have h1 := (hC.coZ i).2
        rw [bar0 i h0] at h1 ⊢
        rw [cZ0 C i h0, map_mul, er, h1]
      · by_cases h1 : i ∈ I
        · rcases lt_or_gt_of_ne h0 with h2 | h2
          · have h3 := (hξ (barH i) (hb i h1) (by rw [bar2]; linarith)).2.1 C
            rw [cZ2 C i h1 h2, cZ1 C _ (hb i h1) (by rw [bar2]; linarith), ← conj_rfl4, h3]
          · have h3 := congrArg SF.conj ((hξ i h1 h2).2.1 C)
            rw [conj_conj'] at h3
            rw [cZ1 C i h1 h2, cZ2 C _ (hb i h1) (by rw [bar2]; linarith), barH_barH, h3]
        · rw [cZ3 C i h1, cZ3 C (barH i) (fun h2 => h1 (by have := hb _ h2; rwa [barH_barH] at this)), map_zero]
  refine ⟨A', Z', hx, hx', ?_⟩
  -- the sum of the source and of the transport, without wave
  have trA : ∀ i : ℕ × ℤ, i.2 = 0 → i ∈ I → ∀ C, (SA C).co i + C.trl i ((A' C).co i) = C.tr ((A' C).co i) :=
    fun i h0 h1 C => by rw [cA0 C i h0]; exact trl_lam C h0 (hI i h1).1 _
  have trZ : ∀ i : ℕ × ℤ, i.2 = 0 → i ∈ I → ∀ C, (SZ C).co i + C.trl i ((Z' C).co i) = C.tr ((Z' C).co i) :=
    fun i h0 h1 C => by rw [cZ0 C i h0]; exact trl_lam C h0 (hI i h1).1 _
  refine lin_WY hS hx h.supA h.supZ h.perA h.perZ h.zA h.zZ (fun i h1 h0 => by linarith [hlow i h1 h0])
    (fun i h0 => ?_) (fun i h0 => ?_) (fun i h0 => ?_) h.wA (fun i h0 => ?_) h.vA h.vZ ?_
  · by_cases h1 : i ∈ I
    · exact ((hx.clA i).tr (s := 149) ev_J2_sub (by have := hlow i h1 h0; push_cast; linarith)).congr' fun C =>
        (trA i h0 h1 C).symm
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [h.supA C i h1, cA3 C i h1, Config.trl_zero_fn, add_zero]
  · by_cases h1 : i ∈ I
    · exact ((hx.clZ i).tr (s := 149) ev_J2_sub (by have := hlow i h1 h0; push_cast; linarith)).congr' fun C =>
        (trZ i h0 h1 C).symm
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [h.supZ C i h1, cZ3 C i h1, Config.trl_zero_fn, add_zero]
  · by_cases h1 : i ∈ I
    · exact ((hx.clM i h0).tr (s := 149) ev_J2_sub (by have := hlow i h1 h0; push_cast; linarith)).congr' fun C => by
        rw [trZ i h0 h1 C, nav_tr (hx.perZ C i)]
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [h.supZ C i h1, cZ3 C i h1, Config.trl_zero_fn, add_zero, Config.nav, Config.av_zero, mul_zero]
  · by_cases h1 : i ∈ I
    · rcases lt_or_gt_of_ne h0 with h2 | h2
      · have h3 := (hξ (barH i) (hb i h1) (by rw [bar2]; linarith)).2.2.conj
        refine RingF.congr h3 ?_
        filter_upwards [hsym] with C hC p _
        refine Eventually.of_forall fun q => congrArg (fun F : Prof => F q) ?_
        have h4 := (hC.coZ (barH i)).1
        rw [barH_barH] at h4
        have h5 := Config.LZl_conj (C := C) (hS.sym.conjZ C) (hS.inX.supZ C) (barH i)
          ((hξ (barH i) (hb i h1) (by rw [bar2]; linarith)).1.supZ C)
        have e : ((barH i).1, -(barH i).2) = i := barH_barH i
        rw [e] at h5
        rw [map_add, h4, ← h5, cZ2 C i h1 h2]
      · exact (hξ i h1 h2).2.2.congr' fun C => by rw [cZ1 C i h1 h2]
    · refine RingF.of_negl (Negl.zero.congr' fun C => ?_)
      rw [h.supZ C i h1, cZ3 C i h1, Config.LZl_zero, add_zero]
  · filter_upwards [h.vZ] with C hC i h0
    rw [cZ0 C i h0]; exact (hC i h0).mul_left _

end Step

end MHD
