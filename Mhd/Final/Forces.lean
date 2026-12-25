/-
Lemma 9.1 of the paper: the forces produced by the layer.
-/
import Mhd.Final.PieceOne

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-! ### From the classes to numbers -/

theorem wcost3 (C : Config k) (J : Config k → Set ℝ) (c : ℕ) (w : List (Fin 3)) :
    wcost ((fr3 J c).cost C) w = (C.Λ ^ c) ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [wcost_cons, ih, List.length_cons, pow_succ, mul_comm]; rfl

/-- The words of bounded length are a finite set. -/
theorem ev_words {m : ℕ} {P : List (Fin 3) → Config k → Prop} (h : ∀ w, w.length ≤ m → ∀ᶠ C in ev k, P w C) :
    ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ m → P w C :=
  (List.finite_length_le (Fin 3) m).eventually_all.2 h

theorem ev_LN (N : ℕ) : ∀ᶠ C : Config k in ev k, C.L ^ N ≤ C.Λ / 4 := by
  filter_upwards [ev_L_pow (k := k) 4 N] with C h
  linarith

/-- The derivatives of a function in a class. -/
theorem IsO.bound3 {J : Config k → Set ℝ} {c m : ℕ} {a e : ℤ} {F : Fam k 3 ℂ} (h : IsO (fr3 J c) F (Wt a one1))
    (he : a + c * m ≤ e) : ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ m → ∀ p ∈ (fr3 J c).R C,
      ‖pdw w (F C) p‖ ≤ C.Λ ^ (e + 1) / 4 := by
  refine ev_words fun w hw => ?_
  obtain ⟨N, hN⟩ := h w
  filter_upwards [hN, ev_LN (k := k) N] with C h1 h2 p hp
  refine (h1 p hp).trans ?_
  rw [wcost3, Wt_one, ← pow_mul]
  have hz := Λz_pos C a
  have hL := pow_pos C.L_pos N
  have h3 : C.Λ ^ (c * w.length) ≤ C.Λ ^ (c * m) := pow_le_pow_right₀ C.one_le_Λ (Nat.mul_le_mul_left _ hw)
  have hp3 := pow_pos C.Λ_pos (c * m)
  have hp4 := pow_pos C.Λ_pos (c * w.length)
  have hΛ := C.Λ_pos
  calc C.Λ ^ (c * w.length) * C.L ^ N * C.Λ ^ a ≤ C.Λ ^ (c * m) * (C.Λ / 4) * C.Λ ^ a := by gcongr
    _ = C.Λ ^ (((c * m : ℕ) : ℤ) + a + 1) / 4 := by
        rw [Λz_add, Λz_add, zpow_natCast, zpow_one]; ring
    _ ≤ C.Λ ^ (e + 1) / 4 := by
        have : C.Λ ^ (((c * m : ℕ) : ℤ) + a + 1) ≤ C.Λ ^ (e + 1) := Λz_le C (by push_cast; linarith)
        linarith

theorem FS.bound {J : Config k → Set ℝ} {m : ℕ} {a b e : ℤ} {F : Fam k 3 ℂ} (h : FS J a b F)
    (ha : a + qq k * m ≤ e) (hb : b + 185 * m ≤ e) : ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ m →
      ∀ p ∈ (fr3 J 185).R C, ‖pdw w (F C) p‖ ≤ C.Λ ^ (e + 1) / 2 := by
  obtain ⟨Ff, Fs, h1, h2, h3⟩ := h
  filter_upwards [h1.bound3 ha, h2.bound3 (by exact_mod_cast hb), h3] with C a1 a2 a3 w hw p hp
  have e1 := (pdw_congr_of_eventuallyEq (a3 p hp) w).eq_of_nhds
  rw [e1, pdw_add]
  refine (norm_add_le _ _).trans ((add_le_add (a1 w hw p hp) (a2 w hw p hp)).trans (le_of_eq (by ring)))

/-! ### The core of the pump -/

/-- The interior of the core of the pump. -/
def CoreP (C : Config k) : Set (Pt 3) := {p | p 0 ∈ C.Ia ∧ p 1 ^ 2 + p 2 ^ 2 < (1 / C.L) ^ 2}

theorem isOpen_CoreP (C : Config k) : IsOpen (CoreP C) := by
  have h1 : IsOpen {p : Pt 3 | p 0 ∈ C.Ia} := isOpen_Ioo.preimage (continuous_apply 0)
  have h2 : IsOpen {p : Pt 3 | p 1 ^ 2 + p 2 ^ 2 < (1 / C.L) ^ 2} := isOpen_lt
    (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)) continuous_const
  exact h1.inter h2

theorem core_loc {C : Config k} {p : Pt 3} (hp : p ∈ CoreP C) :
    ⇑(ofReal C.ψ : SF3 ℂ) =ᶠ[𝓝 p] ⇑(const 0 : SF3 ℂ) ∧
      ∃ w : ℂ, ⇑(lap (ofReal C.φ) : SF3 ℂ) =ᶠ[𝓝 p] ⇑(const w : SF3 ℂ) := by
  have hs : ∀ q ∈ CoreP C, q 0 ∈ Icc C.t₀ C.t₁ ∧ InBall (1 / C.L) q := fun q hq => ⟨C.Ia_sub hq.1, hq.2.le⟩
  obtain ⟨w, _, hw⟩ := C.pump.core_φ
  constructor
  · filter_upwards [(isOpen_CoreP C).mem_nhds hp] with q hq
    obtain ⟨h1, h2⟩ := hs q hq
    change ((C.ψ q : ℝ) : ℂ) = 0
    rw [C.pump.core_ψ q h1 h2, Complex.ofReal_zero]
  · refine ⟨(w : ℂ), ?_⟩
    filter_upwards [(isOpen_CoreP C).mem_nhds hp] with q hq
    obtain ⟨h1, h2⟩ := hs q hq
    have e : (lap (ofReal C.φ) : SF3 ℂ) = ofReal (lap C.φ) := by
      simp only [lap, pd_ofReal, map_add]
    rw [e]
    change ((lap C.φ q : ℝ) : ℂ) = w
    rw [hw q h1 h2]

/-- The support of the layer is in the core of the pump. -/
theorem small_x {C : Config k} {p : Pt 3} (h0 : |C.gz 0 p| < 4) (h1 : |C.gz 1 p| < 4) :
    |p 1| ≤ 1 / (8 * C.L) ∧ |p 2| ≤ 1 / (8 * C.L) := by
  have hL := C.L_pos
  have hΛ := C.Λ_pos
  have key : ∀ i : Fin 2, |p (xi i)| ≤ 1 / (8 * C.L) := by
    intro i
    have h := congrArg (fun F : SF3 ℝ => F p) (C.shr_xx i)
    change C.Λ⁻¹ * (C.Ψ i 0 (p 0) * C.gz 0 p + C.Ψ i 1 (p 0) * C.gz 1 p) = p (xi i) at h
    have b0 := C.lin.bound (p 0) i 0
    have b1 := C.lin.bound (p 0) i 1
    rw [← h, abs_mul, abs_of_pos (inv_pos.2 hΛ)]
    have h2 : |C.Ψ i 0 (p 0) * C.gz 0 p + C.Ψ i 1 (p 0) * C.gz 1 p| ≤ C.L * 4 + C.L * 4 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul b0 h0.le (abs_nonneg _) hL.le
      · rw [abs_mul]; exact mul_le_mul b1 h1.le (abs_nonneg _) hL.le
    have h3 : 64 * C.L ^ 2 ≤ C.Λ := by
      have h4 := C.L20_le_Λ
      have h5 : (2 : ℝ) ^ 18 ≤ C.L ^ 18 := pow_le_pow_left₀ (by norm_num) C.hL 18
      calc 64 * C.L ^ 2 ≤ C.L ^ 18 * C.L ^ 2 := by gcongr; exact le_trans (by norm_num) h5
        _ = C.L ^ 20 := by ring
        _ ≤ _ := h4
    calc C.Λ⁻¹ * _ ≤ C.Λ⁻¹ * (C.L * 4 + C.L * 4) := by gcongr
      _ ≤ 1 / (8 * C.L) := by
          rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_le_one hΛ]
          nlinarith
  exact ⟨key 0, key 1⟩

theorem mem_CoreP {C : Config k} {p : Pt 3} (h : p 0 ∈ C.Ia) (h0 : |C.gz 0 p| < 4) (h1 : |C.gz 1 p| < 4) :
    p ∈ CoreP C := by
  obtain ⟨h2, h3⟩ := small_x h0 h1
  have hL := C.L_pos
  refine ⟨h, ?_⟩
  have e : (1 / C.L) ^ 2 = 64 * (1 / (8 * C.L)) ^ 2 := by field_simp; norm_num
  have h4 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have h5 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  have h6 : 0 < (1 / (8 * C.L)) ^ 2 := by positivity
  rw [e]; linarith

theorem Config.Γ_z (C : Config k) : C.Γ = C.Λ ^ (200 : ℤ) := C.Γ_eq.trans (zpow_natCast C.Λ 200).symm

/-- The amplitude of the layer. -/
theorem Config.ampl_z (C : Config k) : C.ampl = C.Λ ^ (200 - 2 * (qq k : ℤ)) := by
  have h5 : C.lam ^ 2 = C.Λ ^ (2 * (qq k : ℤ)) := by
    rw [C.lam_eq, ← pow_mul, ← zpow_natCast]; congr 1; push_cast; ring
  rw [Config.ampl, h5, C.Γ_z, ← zpow_neg, ← Λz_add]; rfl

namespace LayerData

variable (D : LayerData k)

/-- The stream function `Γλ⁻²Φ^♯`. -/
def phi1 (C : Config k) : SF3 ℂ := const ((C.ampl : ℝ) : ℂ) * C.sh (D.Phi C)
/-- The potential `Γλ⁻²𝐀^♯`. -/
def psi1 (C : Config k) : SF3 ℂ := const ((C.ampl : ℝ) : ℂ) * C.sh (D.AA C)

/-- (5.3) in a neighbourhood of each point of the core. -/
theorem incr_loc {C : Config k} {p : Pt 3} (hp : p ∈ CoreP C) :
    ⇑(FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
        ⇑(const ((C.Γ : ℝ) : ℂ) * C.sh (C.FFp (D.Phi C) (D.AA C)) : SF3 ℂ) ∧
      ⇑(GG (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) =ᶠ[𝓝 p]
        ⇑(const ((C.ampl : ℝ) : ℂ) * C.sh (C.GGp (D.Phi C) (D.AA C)) : SF3 ℂ) := by
  constructor
  · filter_upwards [(isOpen_CoreP C).mem_nhds hp] with q hq
    obtain ⟨h1, w, h2⟩ := core_loc hq
    exact (C.increments_sh (D.Phi C) (D.AA C) hq.1 h1 h2).1
  · filter_upwards [(isOpen_CoreP C).mem_nhds hp] with q hq
    obtain ⟨h1, w, h2⟩ := core_loc hq
    exact (C.increments_sh (D.Phi C) (D.AA C) hq.1 h1 h2).2

theorem pdw_const_mul (c : ℂ) (F : SF3 ℂ) (w : List (Fin 3)) : pdw w (const c * F) = const c * pdw w F := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pdw_cons, ih, pd_mul, pd_const, mul_zero, add_zero, pdw_cons]

/-- **Lemma 9.1.** -/
theorem forces1 : ∀ᶠ C in ev k, ∀ w : List (Fin 3), w.length ≤ k → ∀ p : Pt 3, C.τ 0 ≤ p 0 → p 0 < C.tf →
    |C.gz 0 p| < 4 → |C.gz 1 p| < 4 →
    ‖pdw w (FF (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - FF (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p‖ ≤ C.Λ⁻¹ ∧
    ‖pdw w (GG (ofReal C.φ + D.phi1 C) (ofReal C.ψ + D.psi1 C) - GG (ofReal C.φ) (ofReal C.ψ) : SF3 ℂ) p‖ ≤ C.Λ⁻¹ := by
  obtain ⟨q1, q2, -⟩ := ints k
  have hqk : (qq k : ℤ) = 1000 * (k + 2) := by rw [qq_eq]; push_cast; ring
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hR : (R₁ k : ℤ) = qq k * k + qq k := by rw [q2]; ring
  -- the bounds of the two parts
  have a1 : -(R₁ k : ℤ) + qq k * k ≤ -202 := by rw [hR]; linarith
  have a2 : -(qq k : ℤ) + 185 * k ≤ -202 := by rw [hqk]; linarith
  have a3 : -(R₁ k : ℤ) + qq k * k ≤ (qq k : ℤ) - 199 + 185 * k := by linarith
  have F1 := D.fs_a.1.bound a1 a2
  have F2 := D.fs_b.1.bound a1 a2
  have F3 := D.fs_F2.bound a1 a2
  have G1 := D.fs_a.2.bound a3 le_rfl
  have G2 := D.fs_b.2.bound a3 le_rfl
  have G3 := D.fs_G2.bound a3 le_rfl
  filter_upwards [F1, F2, F3, G1, G2, G3, ev_J1_sub (k := k)] with C f1 f2 f3 g1 g2 g3 hJ w hw p h0 h1 hz0 hz1
  have hIa : p 0 ∈ C.Ia := hJ ⟨h0, h1.trans_le C.tf_lt_tb⟩
  obtain ⟨e1, e2⟩ := D.incr_loc (mem_CoreP hIa hz0 hz1)
  have e1' := (pdw_congr_of_eventuallyEq e1 w).eq_of_nhds
  have e2' := (pdw_congr_of_eventuallyEq e2 w).eq_of_nhds
  have hΛ := C.Λ_pos
  -- the three intervals of time
  have key : ‖pdw w (C.sh (C.FFp (D.Phi C) (D.AA C))) p‖ ≤ C.Λ ^ (-202 + 1 : ℤ) / 2 ∧
      ‖pdw w (C.sh (C.GGp (D.Phi C) (D.AA C))) p‖ ≤ C.Λ ^ ((qq k : ℤ) - 199 + 185 * k + 1) / 2 := by
    by_cases t1 : p 0 < C.τ 1 - C.Λ⁻¹
    · exact ⟨f1 w hw p ⟨⟨h0, t1⟩, hz0, hz1⟩, g1 w hw p ⟨⟨h0, t1⟩, hz0, hz1⟩⟩
    · rw [not_lt] at t1
      by_cases t2 : p 0 < C.tB + (C.pw 182)⁻¹
      · have m : p 0 ∈ Jb C := ⟨C.on_lt.trans_le t1, t2⟩
        exact ⟨f2 w hw p ⟨m, hz0, hz1⟩, g2 w hw p ⟨m, hz0, hz1⟩⟩
      · rw [not_lt] at t2
        have m : p 0 ∈ J2 C := ⟨by have := inv_pos.2 (C.pw_pos 182); linarith, h1⟩
        exact ⟨f3 w hw p ⟨m, hz0, hz1⟩, g3 w hw p ⟨m, hz0, hz1⟩⟩
  constructor
  · rw [e1', pdw_const_mul]
    change ‖((C.Γ : ℝ) : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos C.Γ_pos]
    have hΓ := C.Γ_z
    calc C.Γ * _ ≤ C.Γ * (C.Λ ^ (-202 + 1 : ℤ) / 2) := mul_le_mul_of_nonneg_left key.1 C.Γ_pos.le
      _ = C.Λ ^ (200 + (-202 + 1) : ℤ) / 2 := by rw [hΓ, Λz_add C 200]; ring
      _ ≤ C.Λ ^ (-1 : ℤ) := by
          have h4 : C.Λ ^ (200 + (-202 + 1) : ℤ) ≤ C.Λ ^ (-1 : ℤ) := Λz_le C (by norm_num)
          have := Λz_pos C (-1)
          linarith
      _ = _ := zpow_neg_one _
  · rw [e2', pdw_const_mul]
    change ‖((C.ampl : ℝ) : ℂ) * _‖ ≤ _
    have hA := C.ampl_z
    have hA0 : 0 < C.ampl := by rw [hA]; exact Λz_pos C _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
    calc C.ampl * _ ≤ C.ampl * (C.Λ ^ ((qq k : ℤ) - 199 + 185 * k + 1) / 2) :=
          mul_le_mul_of_nonneg_left key.2 hA0.le
      _ = C.Λ ^ (200 - 2 * (qq k : ℤ) + ((qq k : ℤ) - 199 + 185 * k + 1)) / 2 := by
          rw [hA, Λz_add C (200 - 2 * (qq k : ℤ))]; ring
      _ ≤ C.Λ ^ (-1 : ℤ) := by
          have h4 : C.Λ ^ (200 - 2 * (qq k : ℤ) + ((qq k : ℤ) - 199 + 185 * k + 1)) ≤ C.Λ ^ (-1 : ℤ) :=
            Λz_le C (by rw [hqk]; linarith)
          have := Λz_pos C (-1)
          linarith
      _ = _ := zpow_neg_one _

end LayerData

end MHD
