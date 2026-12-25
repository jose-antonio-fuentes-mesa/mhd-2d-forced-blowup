/-
Section 9.5 of the paper: the new layer (9.10), and the property (b), its size.
-/
import Mhd.Final.Corr

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- The cut-off `η_f`. -/
def etf3 (C : Config k) : SF3 ℂ := ofReal (lift 0 C.etf)

theorem etf3_apply (C : Config k) (p : Pt 3) : etf3 C p = ((C.etf (p 0) : ℝ) : ℂ) := rfl

theorem isO_etf3 {J : Config k → Set ℝ} : IsO (fr3 J 185) (fun C => etf3 C) (Wt 0 one1) :=
  (isO_etf (J := J)).ofReal

/-- The layer vanishes outside of its region. -/
theorem near_zero_out {C : Config k} {H : SF3 ℂ} (hz : Sz C H) (ht : Soff C H) {p : Pt 3} {c : ℕ}
    (hp : p ∉ (fr3 J0 c).R C) : ⇑(etf3 C * H) =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) := by
  have key : ⇑H =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) → ⇑(etf3 C * H) =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) := fun h => by
    filter_upwards [h] with q hq
    rw [coe_mul, Pi.mul_apply, hq]; exact mul_zero _
  have hp' : ¬(p 0 ∈ J0 C ∧ |C.gz 0 p| < 4 ∧ |C.gz 1 p| < 4) := hp
  rw [not_and_or, not_and_or, not_lt, not_lt] at hp'
  rcases hp' with h | h
  · by_cases h1 : p 0 < C.τ 0
    · exact key (ht.near (h1.trans (tOn_lt C).1))
    · have h2 : C.tf ≤ p 0 := by
        by_contra h3
        exact h ⟨not_lt.1 h1, not_le.1 h3⟩
      have hg := C.gr_pos
      have h4 : C.tf - 1 / (4 * C.gr) < p 0 := by
        have : 0 < 1 / (4 * C.gr) := by positivity
        linarith
      have ho : IsOpen {q : Pt 3 | C.tf - 1 / (4 * C.gr) < q 0} := isOpen_lt continuous_const (continuous_apply 0)
      filter_upwards [ho.mem_nhds h4] with q hq
      rw [coe_mul, Pi.mul_apply, etf3_apply, C.etf_zero (le_of_lt hq)]
      change ((0 : ℝ) : ℂ) * _ = (0 : ℂ)
      simp
  · exact key (hz.near h)

/-- Extension by zero to all the points `(t, x)`. -/
theorem IsO.toU {c : ℕ} {a : ℤ} {F : Fam k 3 ℂ} (h : IsO (fr3 J0 c) F (Wt a one1))
    (h0 : ∀ C, ∀ p ∉ (fr3 J0 c).R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ)) : IsO (frU c) F (Wt a one1) := by
  intro w
  obtain ⟨N, hN⟩ := h w
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C h1 p _
  by_cases hp : p ∈ (fr3 J0 c).R C
  · exact h1 p hp
  · rw [(pdw_congr_of_eventuallyEq (h0 C p hp) w).eq_of_nhds, pdw_zero]
    change ‖(0 : ℂ)‖ ≤ _
    have h2 := (wcost_pos ((frU (k := k) c).cost_pos C) w).le
    have h3 := (pow_pos C.L_pos N).le
    have h4 := (Λz_pos C a).le
    rw [norm_zero, Wt_one]; positivity

/-! ### The three intervals of time together -/

/-- The decomposition in a fast and a slow part, on the three intervals of time. -/
def FSJ (a b : ℤ) (F : Fam k 3 ℂ) : Prop := FS Ja a b F ∧ FS Jb a b F ∧ FS J2 a b F

section FSJ

variable {a b a' b' : ℤ} {F G : Fam k 3 ℂ}

theorem FSJ.isO (h : FSJ a b F) {d : ℤ} (ha : a ≤ d) (hb : b ≤ d) : IsO (fr3 J0 (qq k)) F (Wt d one1) :=
  isO_J0 (h.1.isO ha hb) (h.2.1.isO ha hb) (h.2.2.isO ha hb)

theorem FSJ.mul {d : ℤ} (hG : ∀ J : Config k → Set ℝ, IsO (fr3 J 185) G (Wt d one1)) (h : FSJ a b F) :
    FSJ (d + a) (d + b) (fun C => G C * F C) := ⟨h.1.mul (hG _), h.2.1.mul (hG _), h.2.2.mul (hG _)⟩

theorem FSJ.add (h : FSJ a b F) (h' : FSJ a b G) : FSJ a b (fun C => F C + G C) :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, h.2.2.add h'.2.2⟩

theorem FSJ.up (h : FSJ a b F) (ha : a ≤ a') (hb : b ≤ b') : FSJ a' b' F :=
  ⟨h.1.up ha hb, h.2.1.up ha hb, h.2.2.up ha hb⟩

theorem J_sub (C : Config k) : Ja C ⊆ J0 C ∧ Jb C ⊆ J0 C ∧ J2 C ⊆ J0 C := by
  have h1 := C.τ1_le_tB
  have h2 := C.Λinv_pos
  have h3 := C.tB_lt_tf
  have h4 := pw_inv_le_del C
  have h5 := (tOn_lt C)
  have e : C.tf = C.tB + C.del := rfl
  refine ⟨fun t ht => ⟨ht.1, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ht.2⟩⟩
  · have : t < C.τ 1 - C.Λ⁻¹ := ht.2
    linarith
  · have h6 : tOn C + C.Λ⁻¹ < t := ht.1
    linarith [h5.1]
  · have h6 : t < C.tB + (C.pw 182)⁻¹ := ht.2
    linarith
  · have h6 : C.tB < t := ht.1
    linarith [h5.1, h5.2.2]

theorem FSJ.of_fast (h : IsO (fr3 J0 (qq k)) F (Wt a one1)) : FSJ a b F := by
  have key : ∀ J : Config k → Set ℝ, (∀ C, J C ⊆ J0 C) → IsO (fr3 J (qq k)) F (Wt a one1) := fun J hJ =>
    h.mono_frame (Eventually.of_forall fun C p hp => ⟨hJ C hp.1, hp.2⟩) (Eventually.of_forall fun _ _ => le_rfl)
  exact ⟨.of_fast (key _ fun C => (J_sub C).1), .of_fast (key _ fun C => (J_sub C).2.1),
    .of_fast (key _ fun C => (J_sub C).2.2)⟩

/-- The three intervals cover the time of the layer. -/
theorem J_cover {C : Config k} {t : ℝ} (h : t ∈ J0 C) : t ∈ Ja C ∨ t ∈ Jb C ∨ t ∈ J2 C := by
  by_cases t1 : t < C.τ 1 - C.Λ⁻¹
  · exact Or.inl ⟨h.1, t1⟩
  · rw [not_lt] at t1
    by_cases t2 : t < C.tB + (C.pw 182)⁻¹
    · exact Or.inr (Or.inl ⟨C.on_lt.trans_le t1, t2⟩)
    · rw [not_lt] at t2
      exact Or.inr (Or.inr ⟨by have := inv_pos.2 (C.pw_pos 182); linarith, h.2⟩)

theorem FSJ.bound {m : ℕ} {e : ℤ} (h : FSJ a b F) (ha : a + qq k * m ≤ e) (hb : b + 185 * m ≤ e) :
    ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ m → ∀ p ∈ (fr3 J0 185).R C, ‖pdw w (F C) p‖ ≤ C.Λ ^ (e + 1) / 2 := by
  filter_upwards [h.1.bound ha hb, h.2.1.bound ha hb, h.2.2.bound ha hb] with C h1 h2 h3 w hw p hp
  rcases J_cover hp.1 with h | h | h
  · exact h1 w hw p ⟨h, hp.2⟩
  · exact h2 w hw p ⟨h, hp.2⟩
  · exact h3 w hw p ⟨h, hp.2⟩

end FSJ

/-! ### The new layer -/

theorem isO_ampl {J : Config k → Set ℝ} {c : ℕ} :
    IsO (fr3 J c) (fun C : Config k => (const ((C.ampl : ℝ) : ℂ) : SF3 ℂ)) (Wt (200 - 2 * qq k) one1) :=
  isO_const_wt ⟨0, Eventually.of_forall fun C => by
    have h : 0 < C.ampl := by rw [C.ampl_z]; exact Λz_pos C _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, pow_zero, one_mul]; exact C.ampl_z.le⟩

namespace LayerData

variable (D : LayerData k)

/-- The function `η_f φ̃⁽²⁾`. -/
def Gf (C : Config k) : SF3 ℂ := etf3 C * D.phi2 C
/-- **The stream function of the new layer**, (9.10). -/
def phif (C : Config k) : SF3 ℂ := Mol (epsM (qq k) C) (R₂ k) (D.Gf C)
/-- **The potential of the new layer**, (9.10). -/
def psif (C : Config k) : SF3 ℂ := etf3 C * D.psi1 C

theorem fs_phi1 : FSJ (200 - 2 * qq k) (410 - 2 * qq k) (fun C => D.phi1 C) := by
  have h : FSJ 0 210 (fun C => C.sh (D.Phi C)) := ⟨D.fs_Phi_a, D.fs_Phi_b, D.fs_Phi_2⟩
  exact (h.mul (G := fun C : Config k => const ((C.ampl : ℝ) : ℂ)) fun J => isO_ampl).up (by linarith) (by linarith)

theorem fs_psi1 : FSJ (200 - 2 * qq k) (-(qq k : ℤ)) (fun C => D.psi1 C) := by
  have h : FSJ 0 ((qq k : ℤ) - 200) (fun C => C.sh (D.AA C)) := ⟨D.fs_AA_a, D.fs_AA_b, D.fs_AA_2⟩
  exact (h.mul (G := fun C : Config k => const ((C.ampl : ℝ) : ℂ)) fun J => isO_ampl).up (by linarith) (by linarith)

theorem fs_phi2 : FSJ (200 - 2 * qq k) (410 - 2 * qq k) (fun C => D.phi2 C) := by
  obtain ⟨q1, q2, q3, q4, -, -⟩ := ints k
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have h1 : FSJ (200 - 2 * qq k) (410 - 2 * qq k) (fun C => -D.vc C) :=
    .of_fast (D.isO_vc.neg.up (by rw [q4]; nlinarith))
  have h2 := D.fs_phi1.add h1
  have e : (fun C : Config k => D.phi1 C + -D.vc C) = fun C => D.phi2 C := by
    funext C; rw [phi2, sub_eq_add_neg]
  rwa [e] at h2

theorem fs_Gf : FSJ (200 - 2 * qq k) (410 - 2 * qq k) (fun C => D.Gf C) :=
  (D.fs_phi2.mul (G := fun C : Config k => etf3 C) fun J => isO_etf3).up (by linarith) (by linarith)

theorem fs_psif : FSJ (200 - 2 * qq k) (-(qq k : ℤ)) (fun C => D.psif C) :=
  (D.fs_psi1.mul (G := fun C : Config k => etf3 C) fun J => isO_etf3).up (by linarith) (by linarith)

theorem Gf_out (C : Config k) {c : ℕ} : ∀ p ∉ (fr3 J0 c).R C, ⇑(D.Gf C) =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) :=
  fun _ hp => near_zero_out (D.sz_phi2 C) (D.st_phi2 C) hp
theorem psif_out (C : Config k) {c : ℕ} : ∀ p ∉ (fr3 J0 c).R C, ⇑(D.psif C) =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ) :=
  fun _ hp => near_zero_out (D.sz_psi1 C) (D.st_psi1 C) hp

/-- The layer is `O(1)` for all `(t, x)`. -/
theorem isO_Gf : IsO (frU (qq k)) (fun C => D.Gf C) (Wt 0 one1) := by
  obtain ⟨q1, -⟩ := ints k
  exact (D.fs_Gf.isO (d := 0) (by linarith) (by linarith)).toU fun C => D.Gf_out C
theorem isO_psif : IsO (frU (qq k)) (fun C => D.psif C) (Wt 0 one1) := by
  obtain ⟨q1, -⟩ := ints k
  exact (D.fs_psif.isO (d := 0) (by linarith) (by linarith)).toU fun C => D.psif_out C

/-- The first and second derivatives of the layer. -/
theorem sup_deriv : ∀ᶠ C in ev k,
    (∀ i p, ‖pd i (D.Gf C) p‖ ≤ C.Λ ^ (201 - (qq k : ℤ))) ∧ (∀ i j p, ‖pd i (pd j (D.Gf C)) p‖ ≤ C.pw 201) ∧
    (∀ i p, ‖pd i (D.psif C) p‖ ≤ C.Λ ^ (201 - (qq k : ℤ))) ∧
      (∀ i j p, ‖pd i (pd j (D.psif C)) p‖ ≤ C.pw 201) := by
  obtain ⟨q1, -⟩ := ints k
  have a1 := D.fs_Gf.bound (m := 1) (e := 200 - (qq k : ℤ)) (by push_cast; linarith) (by push_cast; linarith)
  have a2 := D.fs_Gf.bound (m := 2) (e := 200) (by push_cast; linarith) (by push_cast; linarith)
  have b1 := D.fs_psif.bound (m := 1) (e := 200 - (qq k : ℤ)) (by push_cast; linarith) (by push_cast; linarith)
  have b2 := D.fs_psif.bound (m := 2) (e := 200) (by push_cast; linarith) (by push_cast; linarith)
  filter_upwards [a1, a2, b1, b2] with C a1 a2 b1 b2
  have hz1 := Λz_pos C (201 - (qq k : ℤ))
  have hz2 := C.pw_pos 201
  have e1 : (200 - (qq k : ℤ)) + 1 = 201 - qq k := by ring
  have e2 : C.Λ ^ ((200 : ℤ) + 1) = C.pw 201 :=
    ((C.pw_z 201).trans (congrArg (fun m : ℤ => C.Λ ^ m) (by norm_num))).symm
  rw [e1] at a1 b1
  rw [e2] at a2 b2
  have key : ∀ {F : SF3 ℂ} {m : ℕ} {K : ℝ}, 0 ≤ K → (∀ p ∉ (fr3 J0 185).R C, ⇑F =ᶠ[𝓝 p] ⇑(0 : SF3 ℂ)) →
      (∀ w : List (Fin 3), w.length ≤ m → ∀ p ∈ (fr3 J0 185).R C, ‖pdw w F p‖ ≤ K / 2) →
      ∀ w : List (Fin 3), w.length ≤ m → ∀ p, ‖pdw w F p‖ ≤ K := by
    intro F m K hK h0 h w hw p
    by_cases hp : p ∈ (fr3 J0 185).R C
    · exact (h w hw p hp).trans (by linarith)
    · rw [(pdw_congr_of_eventuallyEq (h0 p hp) w).eq_of_nhds, pdw_zero]
      change ‖(0 : ℂ)‖ ≤ _
      rwa [norm_zero]
  exact ⟨fun i p => key hz1.le (D.Gf_out C) a1 [i] le_rfl p,
    fun i j p => key hz2.le (D.Gf_out C) a2 [i, j] le_rfl p,
    fun i p => key hz1.le (D.psif_out C) b1 [i] le_rfl p,
    fun i j p => key hz2.le (D.psif_out C) b2 [i, j] le_rfl p⟩

end LayerData

/-! ### Property (b) -/

/-- The constants `A_j` of Proposition 2.3. -/
def Asz (k j : ℕ) : ℝ := 1 + cM (R₂ k) 0 + cM (R₂ k) (j - 2)

theorem cM_nonneg (R n : ℕ) : 0 ≤ cM R n := by
  have := one_le_bB n
  have := qR_nonneg R
  rw [cM]; positivity

theorem lam_rpow (C : Config k) (x : ℝ) : C.lam ^ x = C.Λ ^ ((qq k : ℝ) * x) := by
  rw [C.lam_eq, ← Real.rpow_natCast, ← Real.rpow_mul C.Λ_pos.le]

/-- The comparison of the exponents in property (b). -/
theorem exp_b (hk : 1 ≤ k) : (1000 : ℝ) ≤ qq k * (1 / (k : ℝ)) := by
  have h1 : (qq k : ℝ) = 1000 * (k + 2) := by rw [qq_eq]; push_cast; ring
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [h1, mul_one_div, le_div_iff₀ h2]; linarith

namespace LayerData

variable (D : LayerData k)

/-- **Property (b)** for the stream function. -/
theorem size_phif (hk : 1 ≤ k) : ∀ᶠ C in ev k, ∀ w : List (Fin 3), 1 ≤ w.length → ∀ p,
    ‖pdw w (D.phif C) p‖ ≤ Asz k w.length * C.lam ^ ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ)) := by
  have hb := exp_b hk
  filter_upwards [D.sup_deriv] with C hC w hw p
  obtain ⟨h1, h2, -, -⟩ := hC
  have hε := epsM_pos (qq k) C
  have hΛ := C.Λ_pos
  have hΛ1 := C.one_le_Λ
  have c0 := cM_nonneg (R₂ k) 0
  have c1 := cM_nonneg (R₂ k) (w.length - 2)
  have hl0 := Real.rpow_nonneg C.lam_pos.le ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ))
  by_cases hw1 : w.length = 1
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hw1
    have h3 := norm_pdw_Mol_le hε (R₂ k) [] (h1 i) p
    have e : pdw [i] (D.phif C) = Mol (epsM (qq k) C) (R₂ k) (pd i (D.Gf C)) := pd_Mol _ _ _ _
    rw [e]
    refine (show _ from h3).trans ?_
    rw [List.length_nil, pow_zero, mul_one]
    have h4 : C.Λ ^ (201 - (qq k : ℤ)) ≤ C.lam ^ ((1 + 1 / (k : ℝ)) * ([i] : List (Fin 3)).length - 2 + 1 / (k : ℝ)) := by
      rw [lam_rpow, ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le hΛ1 ?_
      rw [List.length_singleton]; push_cast
      linarith
    have hz := Λz_pos C (201 - (qq k : ℤ))
    calc cM (R₂ k) 0 * C.Λ ^ (201 - (qq k : ℤ)) ≤ Asz k ([i] : List (Fin 3)).length * C.Λ ^ (201 - (qq k : ℤ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hz.le
          rw [Asz]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by rw [Asz]; linarith)
  · -- two derivatives fall on the function, and the rest on the kernel
    obtain ⟨w', i, j, rfl⟩ : ∃ (w' : List (Fin 3)) (i j : Fin 3), w = w' ++ [i, j] := by
      have hl : 2 ≤ w.length := by omega
      refine ⟨w.take (w.length - 2), w[w.length - 2], w[w.length - 1], ?_⟩
      have e1 : w.drop (w.length - 2) = [w[w.length - 2], w[w.length - 1]] := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have e2 : w.length - 2 + 1 = w.length - 1 := by omega
        rw [e2, List.drop_eq_getElem_cons (by omega)]
        have e3 : w.length - 1 + 1 = w.length := by omega
        rw [e3, List.drop_length]
      rw [← e1, List.take_append_drop]
    have e : pdw (w' ++ [i, j]) (D.phif C) = pdw w' (Mol (epsM (qq k) C) (R₂ k) (pd i (pd j (D.Gf C)))) := by
      rw [pdw_append]
      congr 1
      change pd i (pd j (Mol _ _ _)) = _
      rw [pd_Mol, pd_Mol]
    have h3 := norm_pdw_Mol_le hε (R₂ k) w' (h2 i j) p
    have hl : (w' ++ [i, j]).length = w'.length + 2 := by simp
    rw [e]
    refine h3.trans ?_
    rw [hl] at c1 hl0 ⊢
    rw [Nat.add_sub_cancel] at c1
    set n := w'.length
    have h4 : (epsM (qq k) C)⁻¹ ^ n * C.pw 201 ≤
        C.lam ^ ((1 + 1 / (k : ℝ)) * ((n + 2 : ℕ) : ℝ) - 2 + 1 / (k : ℝ)) := by
      have e2 : (epsM (qq k) C)⁻¹ ^ n * C.pw 201 = C.pw ((qq k + 1) * n + 201) := by
        rw [epsM, inv_inv, ← pow_succ, ← pow_mul, C.pw_add, C.pw_eq ((qq k + 1) * n)]
      rw [e2, C.pw_z, lam_rpow, ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le hΛ1 ?_
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h5 : (n : ℝ) + 201 ≤ (qq k * (1 / (k : ℝ))) * (n + 3) := by nlinarith
      have e3 : (qq k : ℝ) * ((1 + 1 / (k : ℝ)) * ((n + 2 : ℕ) : ℝ) - 2 + 1 / (k : ℝ)) =
          qq k * n + (qq k * (1 / (k : ℝ))) * (n + 3) := by push_cast; ring
      rw [e3]; push_cast; linarith
    have hz : 0 ≤ (epsM (qq k) C)⁻¹ ^ n * C.pw 201 :=
      mul_nonneg (pow_nonneg (inv_pos.2 hε).le n) (C.pw_pos 201).le
    have hA : cM (R₂ k) n ≤ Asz k (n + 2) := by rw [Asz, Nat.add_sub_cancel]; linarith
    have hA0 : 0 ≤ Asz k (n + 2) := c1.trans hA
    calc cM (R₂ k) n * (epsM (qq k) C)⁻¹ ^ n * C.pw 201
        = cM (R₂ k) n * ((epsM (qq k) C)⁻¹ ^ n * C.pw 201) := by ring
      _ ≤ Asz k (n + 2) * ((epsM (qq k) C)⁻¹ ^ n * C.pw 201) := mul_le_mul_of_nonneg_right hA hz
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hA0

/-- **Property (b)** for the potential. -/
theorem size_psif (hk : 1 ≤ k) : ∀ᶠ C in ev k, ∀ w : List (Fin 3), 1 ≤ w.length → w.length ≤ 2 → ∀ p,
    ‖pdw w (D.psif C) p‖ ≤ Asz k w.length * C.lam ^ ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ)) := by
  have hb := exp_b hk
  filter_upwards [D.sup_deriv] with C hC w hw hw2 p
  obtain ⟨-, -, h1, h2⟩ := hC
  have hΛ1 := C.one_le_Λ
  have c0 := cM_nonneg (R₂ k) 0
  have c1 := cM_nonneg (R₂ k) (w.length - 2)
  have hA : 1 ≤ Asz k w.length := by rw [Asz]; linarith
  have key : ∀ {n : ℤ}, (n : ℝ) ≤ (qq k : ℝ) * ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ)) →
      ‖pdw w (D.psif C) p‖ ≤ C.Λ ^ n →
      ‖pdw w (D.psif C) p‖ ≤ Asz k w.length * C.lam ^ ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ)) := by
    intro n hn h
    refine h.trans ?_
    have h4 : C.Λ ^ n ≤ C.lam ^ ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ)) := by
      rw [lam_rpow, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hΛ1 hn
    have := Real.rpow_nonneg C.lam_pos.le ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ))
    exact h4.trans (le_mul_of_one_le_left this hA)
  rcases (by omega : w.length = 1 ∨ w.length = 2) with hl | hl
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hl
    refine key (n := 201 - (qq k : ℤ)) ?_ (h1 i p)
    rw [List.length_singleton]; push_cast; linarith
  · obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 hl
    refine key (n := ((201 : ℕ) : ℤ)) ?_ ((h2 i j p).trans (C.pw_z 201).le)
    have e : (([i, j] : List (Fin 3)).length : ℝ) = 2 := by norm_num
    rw [e]; push_cast
    have e3 : (qq k : ℝ) * ((1 + 1 / (k : ℝ)) * 2 - 2 + 1 / (k : ℝ)) = 3 * (qq k * (1 / (k : ℝ))) := by ring
    rw [e3]; linarith

end LayerData

end MHD
