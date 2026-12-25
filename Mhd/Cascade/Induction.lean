/-
The cascade (Section 2.4 of the paper): choice of the constants, the induction hypotheses, the
inductive step, and the sequence of pumps.
-/
import Mhd.Cascade.InitialPump

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The constants of the one-step proposition for all `k ≥ 2` and `c ∈ (0, 1]`. -/
structure StepConsts where
  Q : ℕ → ℕ
  c' : ℕ → ℝ
  M : ℕ → ℝ → ℝ
  Ls : ℕ → ℝ → ℝ
  m : ℕ → ℝ → ℕ
  A : ℕ → ℝ → ℕ → ℝ
  hQ : ∀ k, 2 ≤ k → k ≤ Q k
  hc' : ∀ k, 2 ≤ k → 0 < c' k ∧ c' k ≤ 1
  hLs : ∀ k c, 2 ≤ k → 0 < c → c ≤ 1 → 2 ≤ Ls k c
  step : ∀ k c, 2 ≤ k → 0 < c → c ≤ 1 → ∀ (L t₀ t₁ : ℝ) (φ ψ : SF3 ℝ), Ls k c ≤ L →
    IsPump L c (M k c) (m k c) t₀ t₁ φ ψ → ∃ (t₀' t₁' : ℝ) (φ' ψ' : SF3 ℝ),
      IsLayer k (c' k) (A k c) L (L ^ Q k) t₀ t₁ φ ψ t₀' t₁' φ' ψ'

theorem exists_stepConsts (H : ∀ k, 2 ≤ k → OneStep k) : Nonempty StepConsts := by
  classical
  choose! Q c' hQ hc0 hc1 h using H
  choose! M Ls m A hM hLs hstep using h
  exact ⟨⟨Q, c', M, Ls, m, A, hQ, fun k hk => ⟨hc0 k hk, hc1 k hk⟩,
    fun k c hk h0 h1 => hLs k hk c h0 h1,
    fun k c hk h0 h1 L t₀ t₁ φ ψ hL hp => hstep k hk c h0 h1 L t₀ t₁ φ ψ hL hp⟩⟩

variable (K : StepConsts) (A0 : ℕ → ℝ)

/-- The finite set `𝒞_k = {1/4, c'(2), …, c'(k)}`. -/
def CC (k : ℕ) : Finset ℝ := insert (1 / 4) ((Finset.Icc 2 k).image K.c')

/-- The constants `𝖡_j(k)`. -/
def BB (j k : ℕ) : ℝ := A0 j + ∑ k' ∈ Finset.Icc 2 k, ∑ c ∈ CC K k', |K.A k' c j|

/-- `m_k`, the maximum of `m(k, c)` for `c ∈ 𝒞_k`. -/
def mm (k : ℕ) : ℕ := (CC K k).sup (K.m k)

/-- The thresholds `L̄_k` of (2.3). -/
def Lbar (k : ℕ) : ℝ :=
  2 + ∑ c ∈ CC K k, (|K.Ls k c| + |K.M k c|) + ∑ j ∈ Finset.range (mm K k + 3), 2 * BB K A0 j k

variable {K A0}

theorem CC_mono {k k' : ℕ} (h : k ≤ k') : CC K k ⊆ CC K k' :=
  Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.Icc_subset_Icc_right h))

theorem c'_mem_CC {k : ℕ} (h : 2 ≤ k) : K.c' k ∈ CC K k :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨h, le_rfl⟩))

theorem CC_bounds {k : ℕ} {c : ℝ} (h : c ∈ CC K k) : 0 < c ∧ c ≤ 1 := by
  rw [CC, Finset.mem_insert, Finset.mem_image] at h
  rcases h with h | ⟨k', hk', h⟩
  · rw [h]; norm_num
  · rw [← h]; exact K.hc' k' (Finset.mem_Icc.1 hk').1

theorem BB_mono {k k' : ℕ} (h : k ≤ k') (j : ℕ) : BB K A0 j k ≤ BB K A0 j k' := by
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) ?_)
  intro i _ _
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem A0_le_BB (j k : ℕ) : A0 j ≤ BB K A0 j k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem A_le_BB (hA0 : ∀ j, 1 ≤ A0 j) {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c ∈ CC K k) (j : ℕ) :
    K.A k c j ≤ BB K A0 j k := by
  have h1 : |K.A k c j| ≤ ∑ c ∈ CC K k, |K.A k c j| :=
    Finset.single_le_sum (f := fun c => |K.A k c j|) (fun _ _ => abs_nonneg _) hc
  have h2 : ∑ c ∈ CC K k, |K.A k c j| ≤ ∑ k' ∈ Finset.Icc 2 k, ∑ c ∈ CC K k', |K.A k' c j| :=
    Finset.single_le_sum (f := fun k' => ∑ c ∈ CC K k', |K.A k' c j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
  have h3 := hA0 j
  have h4 := le_abs_self (K.A k c j)
  rw [BB]; linarith

theorem one_le_BB (hA0 : ∀ j, 1 ≤ A0 j) (j k : ℕ) : 1 ≤ BB K A0 j k := (hA0 j).trans (A0_le_BB j k)

theorem Lbar_facts (hA0 : ∀ j, 1 ≤ A0 j) (k : ℕ) : 2 ≤ Lbar K A0 k ∧
    (∀ c ∈ CC K k, K.Ls k c ≤ Lbar K A0 k ∧ K.M k c ≤ Lbar K A0 k) ∧
    ∀ j ≤ mm K k + 2, 2 * BB K A0 j k ≤ Lbar K A0 k := by
  have p1 : 0 ≤ ∑ c ∈ CC K k, (|K.Ls k c| + |K.M k c|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have p2 : ∀ j ∈ Finset.range (mm K k + 3), 0 ≤ 2 * BB K A0 j k := fun j _ => by
    linarith [one_le_BB (K := K) hA0 j k]
  have p3 := Finset.sum_nonneg p2
  refine ⟨by rw [Lbar]; linarith, fun c hc => ?_, fun j hj => ?_⟩
  · have h1 : |K.Ls k c| + |K.M k c| ≤ ∑ c ∈ CC K k, (|K.Ls k c| + |K.M k c|) :=
      Finset.single_le_sum (f := fun c => |K.Ls k c| + |K.M k c|) (fun _ _ => by positivity) hc
    have := le_abs_self (K.Ls k c)
    have := le_abs_self (K.M k c)
    have := abs_nonneg (K.Ls k c)
    have := abs_nonneg (K.M k c)
    rw [Lbar]
    constructor <;> linarith
  · have h1 := Finset.single_le_sum p2 (Finset.mem_range.2 (by omega : j < mm K k + 3))
    rw [Lbar]; linarith

/-- The data of one step of the cascade. -/
structure St where
  k : ℕ
  c : ℝ
  L : ℝ
  b : ℝ
  e : ℝ
  φ : SF3 ℝ
  ψ : SF3 ℝ

variable (K A0)

/-- The induction hypotheses. -/
structure Inv (s : St) : Prop where
  k2 : 2 ≤ s.k
  cC : s.c ∈ CC K s.k
  L_ge : Lbar K A0 s.k ≤ s.L
  pump : IsPump s.L s.c (K.M s.k s.c) (K.m s.k s.c) s.b s.e s.φ s.ψ
  /-- (2.4) -/
  size : ∀ w : List (Fin 3), 1 ≤ w.length → ∀ p : Pt 3, p 0 ≤ s.e →
    |pdw w s.φ p| ≤ 2 * BB K A0 w.length s.k * s.L ^ (2 * w.length - 1)

/-- The relation between two consecutive steps. -/
structure Next (s s' : St) : Prop where
  layer : IsLayer s.k (K.c' s.k) (K.A s.k s.c) s.L s'.L s.b s.e s.φ s.ψ s'.b s'.e
    (s'.φ - s.φ) (s'.ψ - s.ψ)
  L_eq : s'.L = s.L ^ K.Q s.k
  k_eq : (s'.k = s.k + 1 ∧ Lbar K A0 (s.k + 1) ≤ s.L) ∨ (s'.k = s.k ∧ s.L < Lbar K A0 (s.k + 1))

variable {K A0}

theorem Rotates.mono_M {φ : SF3 ℝ} {t₀ t₁ L c M M' Ω : ℝ} (h : Rotates φ t₀ t₁ L c M Ω)
    (hM : M' ≤ M) : Rotates φ t₀ t₁ L c M' Ω :=
  ⟨h.Ω_pos, h.Ω_le, h.d_ge, h.d_le, h.e₁_le, h.e₂_le, h.d'_le, h.turn, hM.trans h.turns⟩

theorem exponent_le {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) :
    (1 + 1 / (k : ℝ)) * j - 2 + 1 / (k : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk'
  have h2 : ((2 * j - 1 : ℕ) : ℝ) = 2 * j - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2]
  nlinarith

theorem exists_next (hA0 : ∀ j, 1 ≤ A0 j) {s : St} (h : Inv K A0 s) :
    ∃ s' : St, Inv K A0 s' ∧ Next K A0 s s' := by
  obtain ⟨hc0, hc1⟩ := CC_bounds h.cC
  obtain ⟨hL2, hLc, hLB⟩ := Lbar_facts (K := K) hA0 s.k
  have L2 : 2 ≤ s.L := hL2.trans h.L_ge
  have L0 : 0 < s.L := by linarith
  have L1 : 1 ≤ s.L := by linarith
  obtain ⟨t₀', t₁', φ', ψ', hl⟩ := K.step s.k s.c h.k2 hc0 hc1 s.L s.b s.e s.φ s.ψ
    ((hLc s.c h.cC).1.trans h.L_ge) h.pump
  have hQ2 : 2 ≤ K.Q s.k := h.k2.trans (K.hQ s.k h.k2)
  set lam : ℝ := s.L ^ K.Q s.k with hlam
  have hlam2 : s.L ^ 2 ≤ lam := pow_le_pow_right₀ L1 hQ2
  have hlamL : s.L ≤ lam := by nlinarith
  have hlam1 : 1 ≤ lam := L1.trans hlamL
  -- the new value of `k`
  obtain ⟨k', hk', hkk', hLk'⟩ : ∃ k', ((k' = s.k + 1 ∧ Lbar K A0 (s.k + 1) ≤ s.L) ∨
      (k' = s.k ∧ s.L < Lbar K A0 (s.k + 1))) ∧ s.k ≤ k' ∧ Lbar K A0 k' ≤ s.L := by
    by_cases hc : Lbar K A0 (s.k + 1) ≤ s.L
    · exact ⟨s.k + 1, Or.inl ⟨rfl, hc⟩, by omega, hc⟩
    · exact ⟨s.k, Or.inr ⟨rfl, not_le.1 hc⟩, le_rfl, h.L_ge⟩
  have k'2 : 2 ≤ k' := h.k2.trans hkk'
  have hcC : K.c' s.k ∈ CC K k' := CC_mono hkk' (c'_mem_CC h.k2)
  obtain ⟨-, hLc', hLB'⟩ := Lbar_facts (K := K) hA0 k'
  -- the size of the new stream function
  have hsize : ∀ w : List (Fin 3), 1 ≤ w.length → ∀ p : Pt 3, p 0 ≤ t₁' →
      |pdw w (s.φ + φ') p| ≤ 2 * BB K A0 w.length k' * lam ^ (2 * w.length - 1) := by
    intro w hw p hp
    have h1 := h.size w hw p (hp.trans hl.t₁_le)
    have h2 := hl.size_φ w hw p hp
    have hB := one_le_BB (K := K) hA0 w.length s.k
    have h3 : K.A s.k s.c w.length *
        lam ^ ((1 + 1 / (s.k : ℝ)) * w.length - 2 + 1 / (s.k : ℝ)) ≤
        BB K A0 w.length s.k * lam ^ (2 * w.length - 1) := by
      refine mul_le_mul (A_le_BB hA0 h.k2 h.cC _) ?_ (Real.rpow_nonneg (by linarith) _) (by linarith)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlam1 (exponent_le h.k2 hw)
    have h4 : 2 * s.L ^ (2 * w.length - 1) ≤ lam ^ (2 * w.length - 1) := by
      have e1 : (s.L ^ 2) ^ (2 * w.length - 1) ≤ lam ^ (2 * w.length - 1) := by gcongr
      have e2 : (s.L ^ 2) ^ (2 * w.length - 1) =
          s.L ^ (2 * w.length - 1) * s.L ^ (2 * w.length - 1) := by ring
      have e3 : 2 ≤ s.L ^ (2 * w.length - 1) :=
        L2.trans (le_self_pow₀ L1 (by omega))
      have e4 : 0 < s.L ^ (2 * w.length - 1) := by positivity
      nlinarith
    have h5 : BB K A0 w.length s.k ≤ BB K A0 w.length k' := BB_mono hkk' _
    have hlp : 0 ≤ lam ^ (2 * w.length - 1) := by positivity
    rw [pdw_add, coe_add, Pi.add_apply]
    calc |pdw w s.φ p + pdw w φ' p| ≤ |pdw w s.φ p| + |pdw w φ' p| := abs_add_le _ _
      _ ≤ 2 * BB K A0 w.length s.k * s.L ^ (2 * w.length - 1) +
          BB K A0 w.length s.k * lam ^ (2 * w.length - 1) := add_le_add h1 (h2.trans h3)
      _ ≤ 2 * BB K A0 w.length s.k * lam ^ (2 * w.length - 1) := by nlinarith
      _ ≤ 2 * BB K A0 w.length k' * lam ^ (2 * w.length - 1) := by gcongr
  have hI : Icc t₀' t₁' ⊆ Icc s.b s.e := Icc_subset_Icc hl.t₀_lt.le hl.t₁_le
  have hball : ∀ {p : Pt 3}, InBall (1 / lam) p → InBall (1 / s.L) p := fun hp =>
    hp.mono (by positivity) (one_div_le_one_div_of_le L0 hlamL)
  refine ⟨⟨k', K.c' s.k, lam, t₀', t₁', s.φ + φ', s.ψ + ψ'⟩, ?_, ?_⟩
  · refine ⟨k'2, hcC, hLk'.trans hlamL, ?_, hsize⟩
    constructor
    · exact hl.t_lt
    · intro t x y
      simp only [coe_add, Pi.add_apply, h.pump.even t x y, hl.even t x y]
    · intro t x y
      simp only [coe_add, Pi.add_apply, h.pump.odd t x y, hl.odd t x y]; ring
    · intro p hp hb
      simp only [coe_add, Pi.add_apply, h.pump.core_ψ p (hI hp) (hball hb), hl.core_ψ p hp hb, add_zero]
    · obtain ⟨w₀, hw0, hw⟩ := h.pump.core_φ
      obtain ⟨w₁, hw1, hw'⟩ := hl.core_φ
      refine ⟨w₀ + w₁, by linarith, fun p hp hb => ?_⟩
      have e : lap (s.φ + φ') = lap s.φ + lap φ' := by simp only [lap, map_add]; ring
      rw [e, coe_add, Pi.add_apply, hw p (hI hp) (hball hb), hw' p hp hb]
    · intro w hw hi p hp _
      have hlen : 1 ≤ w.length := by
        obtain ⟨i, hi, _⟩ := hi
        exact List.length_pos_of_mem hi
      have hmm : w.length ≤ mm K k' + 2 :=
        (hw.trans (Finset.le_sup (f := K.m k') hcC)).trans (by simp [mm])
      have h1 := hLB' _ hmm
      calc |pdw w (s.φ + φ') p| ≤ 2 * BB K A0 w.length k' * lam ^ (2 * w.length - 1) :=
            hsize w hlen p hp.2
        _ ≤ lam * lam ^ (2 * w.length - 1) := by
            gcongr
            exact h1.trans (hLk'.trans hlamL)
        _ = lam ^ (2 * w.length) := by
            rw [← pow_succ']; congr 1; omega
    · obtain ⟨Ω, hΩ⟩ := hl.rot
      exact ⟨Ω, hΩ.mono_M ((hLc' _ hcC).2.trans hLk')⟩
  · refine ⟨?_, rfl, hk'⟩
    simp only [add_sub_cancel_left]
    exact hl

/-- The initial step. -/
theorem exists_init (hA0 : ∀ j, 1 ≤ A0 j)
    (hA : ∀ L : ℝ, 1 ≤ L → ∀ (w : List (Fin 3)) (p : Pt 3), |pdw w (phi₀ L) p| ≤ A0 w.length * L) :
    ∃ L : ℝ, 1 ≤ L ∧ Inv K A0 ⟨2, 1 / 4, L, 1, 2, phi₀ L, 0⟩ := by
  obtain ⟨L₁, h1, h2⟩ := isPump_phi₀ (K.M 2 (1 / 4)) (K.m 2 (1 / 4))
  refine ⟨max L₁ (Lbar K A0 2), (by linarith : (1 : ℝ) ≤ L₁).trans (le_max_left _ _), ?_⟩
  set L := max L₁ (Lbar K A0 2) with hL
  have L1 : 1 ≤ L := (by linarith : (1 : ℝ) ≤ L₁).trans (le_max_left _ _)
  refine ⟨le_rfl, Finset.mem_insert_self _ _, le_max_right _ _, h2 _ (le_max_left _ _), ?_⟩
  intro w hw p _
  refine (hA L L1 w p).trans ?_
  have e1 := A0_le_BB (K := K) (A0 := A0) w.length 2
  have e2 := one_le_BB (K := K) hA0 w.length 2
  have e3 : L ≤ L ^ (2 * w.length - 1) := le_self_pow₀ L1 (by omega)
  have e4 : 0 ≤ L := by linarith
  have e5 := hA0 w.length
  change _ ≤ 2 * BB K A0 w.length 2 * L ^ (2 * w.length - 1)
  nlinarith [mul_le_mul e1 e3 e4 (by linarith : (0 : ℝ) ≤ BB K A0 w.length 2)]

/-- **The sequence of pumps.** -/
theorem exists_cascade (H : ∀ k, 2 ≤ k → OneStep k) :
    ∃ (K : StepConsts) (A0 : ℕ → ℝ) (S : ℕ → St), (∀ j, 1 ≤ A0 j) ∧
      (∃ L : ℝ, 1 ≤ L ∧ S 0 = ⟨2, 1 / 4, L, 1, 2, phi₀ L, 0⟩) ∧
      (∀ n, Inv K A0 (S n)) ∧ ∀ n, Next K A0 (S n) (S (n + 1)) := by
  classical
  obtain ⟨K⟩ := exists_stepConsts H
  obtain ⟨A0, hA0, hA⟩ := exists_bound_phi₀
  obtain ⟨L, hL1, hL⟩ := exists_init (K := K) hA0 hA
  choose! nx hnx1 hnx2 using fun (s : St) (h : Inv K A0 s) => exists_next hA0 h
  let S : ℕ → St := fun n => Nat.rec ⟨2, 1 / 4, L, 1, 2, phi₀ L, 0⟩ (fun _ s => nx s) n
  have hInv : ∀ n, Inv K A0 (S n) := by
    intro n
    induction n with
    | zero => exact hL
    | succ n ih => exact hnx1 _ ih
  exact ⟨K, A0, S, hA0, ⟨L, hL1, rfl⟩, hInv, fun n => hnx2 _ (hInv n)⟩

end MHD
