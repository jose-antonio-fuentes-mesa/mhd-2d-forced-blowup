/-
Elementary properties of the sequence of pumps: scales, times, supports, and the way in which the
functions `φ_n, ψ_n` stabilise.
-/
import Mhd.Cascade.Induction

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The sequence of pumps constructed in `exists_cascade`. -/
structure Casc (K : StepConsts) (A0 : ℕ → ℝ) (S : ℕ → St) : Prop where
  A0_ge : ∀ j, 1 ≤ A0 j
  init : ∃ L : ℝ, 1 ≤ L ∧ S 0 = ⟨2, 1 / 4, L, 1, 2, phi₀ L, 0⟩
  inv : ∀ n, Inv K A0 (S n)
  next : ∀ n, Next K A0 (S n) (S (n + 1))

namespace Casc

variable {K : StepConsts} {A0 : ℕ → ℝ} {S : ℕ → St} (h : Casc K A0 S)

include h

theorem L_two (n : ℕ) : 2 ≤ (S n).L := (Lbar_facts h.A0_ge _).1.trans (h.inv n).L_ge

theorem L_pos (n : ℕ) : 0 < (S n).L := by linarith [h.L_two n]

theorem Q_ge (n : ℕ) : (S n).k ≤ K.Q (S n).k := K.hQ _ (h.inv n).k2

theorem L_sq (n : ℕ) : (S n).L ^ 2 ≤ (S (n + 1)).L := by
  rw [(h.next n).L_eq]
  exact pow_le_pow_right₀ (by linarith [h.L_two n]) ((h.inv n).k2.trans (h.Q_ge n))

theorem L_double (n : ℕ) : 2 * (S n).L ≤ (S (n + 1)).L := by
  have := h.L_sq n
  have := h.L_two n
  nlinarith

theorem L_ge (n : ℕ) : 2 ^ (n + 1) ≤ (S n).L := by
  induction n with
  | zero => simpa using h.L_two 0
  | succ n ih => have := h.L_double n; rw [pow_succ]; linarith

theorem L_mono : Monotone fun n => (S n).L :=
  monotone_nat_of_le_succ fun n => by have := h.L_double n; have := h.L_pos n; linarith

theorem tendsto_L : Tendsto (fun n => (S n).L) atTop atTop := by
  refine tendsto_atTop_mono h.L_ge ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)

theorem summable_L_inv : Summable fun n => ((S n).L)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun n => (inv_pos.2 (h.L_pos n)).le) (fun n => ?_)
    summable_geometric_two
  have h1 := h.L_ge n
  rw [one_div, inv_pow]
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact inv_anti₀ (by positivity) (h2.trans h1)

theorem b_lt (n : ℕ) : (S n).b < (S (n + 1)).b := (h.next n).layer.t₀_lt

theorem e_le (n : ℕ) : (S (n + 1)).e ≤ (S n).e := (h.next n).layer.t₁_le

theorem b_mono : StrictMono fun n => (S n).b := strictMono_nat_of_lt_succ h.b_lt

theorem e_anti : Antitone fun n => (S n).e := antitone_nat_of_succ_le h.e_le

theorem b_lt_e (m n : ℕ) : (S m).b < (S n).e := by
  rcases le_total m n with hmn | hmn
  · exact (h.b_mono.monotone hmn).trans_lt (h.inv n).pump.lt
  · exact (h.inv m).pump.lt.trans_le (h.e_anti hmn)

theorem b_zero : (S 0).b = 1 := by obtain ⟨L, _, hL⟩ := h.init; rw [hL]

theorem e_zero : (S 0).e = 2 := by obtain ⟨L, _, hL⟩ := h.init; rw [hL]

/-- The blow-up time. -/
theorem bddAbove_b : BddAbove (range fun n => (S n).b) :=
  ⟨(S 0).e, by rintro _ ⟨n, rfl⟩; exact (h.b_lt_e n 0).le⟩

theorem exists_T : ∃ T : ℝ, 1 < T ∧ T ≤ 2 ∧ (∀ n, (S n).b < T) ∧ (∀ n, T ≤ (S n).e) ∧
    ∀ t < T, ∃ n, t < (S n).b := by
  refine ⟨⨆ n, (S n).b, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = (S 0).b := h.b_zero.symm
      _ < (S 1).b := h.b_lt 0
      _ ≤ _ := le_ciSup h.bddAbove_b 1
  · exact ciSup_le fun n => (h.b_lt_e n 0).le.trans h.e_zero.le
  · exact fun n => (h.b_lt n).trans_le (le_ciSup h.bddAbove_b (n + 1))
  · exact fun n => ciSup_le fun m => (h.b_lt_e m n).le
  · intro t ht
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup ht
    exact ⟨n, hn⟩

theorem k_mono : Monotone fun n => (S n).k := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases (h.next n).k_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem tendsto_k : Tendsto (fun n => (S n).k) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone h.k_mono fun k₀ => ?_
  by_contra hc
  push Not at hc
  -- the sequence `k_n` is bounded, so it is constant from some point on
  have hbdd : ∀ n, (S n).k < k₀ := hc
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, (S n).k ≤ (S n₀).k := by
    have hf : (range fun n => (S n).k).Finite :=
      (finite_Iio k₀).subset (by rintro _ ⟨n, rfl⟩; exact hbdd n)
    obtain ⟨x, ⟨n₀, rfl⟩, hx⟩ := hf.exists_maximal (range_nonempty _)
    refine ⟨n₀, fun n => ?_⟩
    rcases le_total (S n).k (S n₀).k with h1 | h1
    · exact h1
    · exact hx (mem_range_self n) h1
  have hconst : ∀ n ≥ n₀, (S n).k = (S n₀).k := fun n hn => le_antisymm (hn₀ n) (h.k_mono hn)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h.tendsto_L.eventually_ge_atTop (Lbar K A0 ((S n₀).k + 1)))
  set n := max n₀ n₁
  have e1 := hconst n (le_max_left _ _)
  have e2 := hconst (n + 1) ((le_max_left _ _).trans (Nat.le_succ _))
  have e3 := hn₁ n (le_max_right _ _)
  rcases (h.next n).k_eq with ⟨h1, _⟩ | ⟨_, h2⟩
  · omega
  · rw [e1] at h2; linarith

/-! ### Supports of the layers -/

theorem layer_φ_eq_zero {n : ℕ} {p : Pt 3} (hp : p 0 ≤ (S n).b ∨ ¬ InBall (1 / (4 * (S n).L)) p) :
    (S (n + 1)).φ p = (S n).φ p := by
  by_contra hne
  have h1 : p ∈ tsupport (⇑((S (n + 1)).φ - (S n).φ)) := by
    refine subset_tsupport _ ?_
    rw [Function.mem_support, coe_sub, Pi.sub_apply]
    exact sub_ne_zero.2 hne
  have h2 := (h.next n).layer.supp_φ h1
  rcases hp with hp | hp
  · exact absurd h2.1 (not_lt.2 hp)
  · exact hp h2.2

theorem layer_ψ_eq_zero {n : ℕ} {p : Pt 3} (hp : p 0 ≤ (S n).b ∨ ¬ InBall (1 / (4 * (S n).L)) p) :
    (S (n + 1)).ψ p = (S n).ψ p := by
  by_contra hne
  have h1 : p ∈ tsupport (⇑((S (n + 1)).ψ - (S n).ψ)) := by
    refine subset_tsupport _ ?_
    rw [Function.mem_support, coe_sub, Pi.sub_apply]
    exact sub_ne_zero.2 hne
  have h2 := (h.next n).layer.supp_ψ h1
  rcases hp with hp | hp
  · exact absurd h2.1 (not_lt.2 hp)
  · exact hp h2.2

theorem ball_anti {m n : ℕ} (hmn : n ≤ m) {p : Pt 3} (hp : ¬ InBall (1 / (4 * (S n).L)) p) :
    ¬ InBall (1 / (4 * (S m).L)) p := fun h1 => hp (h1.mono
  (by have := h.L_pos m; positivity)
  (one_div_le_one_div_of_le (by have := h.L_pos n; positivity)
    (by have := h.L_mono hmn; simp only at this; linarith)))

theorem φ_stable {m n : ℕ} (hmn : n ≤ m) {p : Pt 3}
    (hp : p 0 ≤ (S n).b ∨ ¬ InBall (1 / (4 * (S n).L)) p) : (S m).φ p = (S n).φ p := by
  induction m, hmn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [h.layer_φ_eq_zero, ih]
    rcases hp with hp | hp
    · exact Or.inl (hp.trans (h.b_mono.monotone hm))
    · exact Or.inr (h.ball_anti hm hp)

theorem ψ_stable {m n : ℕ} (hmn : n ≤ m) {p : Pt 3}
    (hp : p 0 ≤ (S n).b ∨ ¬ InBall (1 / (4 * (S n).L)) p) : (S m).ψ p = (S n).ψ p := by
  induction m, hmn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [h.layer_ψ_eq_zero, ih]
    rcases hp with hp | hp
    · exact Or.inl (hp.trans (h.b_mono.monotone hm))
    · exact Or.inr (h.ball_anti hm hp)

theorem not_inBall_of_large {n : ℕ} {p : Pt 3} (hp : 1 < |p 1| ∨ 1 < |p 2|) :
    ¬ InBall (1 / (4 * (S n).L)) p := by
  intro h1
  have h2 : 1 / (4 * (S n).L) ≤ 1 := by
    rw [div_le_one (by have := h.L_pos n; positivity)]; linarith [h.L_two n]
  have h3 : p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 / (4 * (S n).L) := by have := h.L_pos n; positivity
    exact le_trans h1 (by nlinarith)
  rcases hp with hp | hp
  · have : 1 < p 1 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 2)]
  · have : 1 < p 2 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 1)]

/-- All the stream functions vanish for `|x|_∞ > 1`. -/
theorem φ_eq_zero {n : ℕ} {p : Pt 3} (hp : 1 < |p 1| ∨ 1 < |p 2|) : (S n).φ p = 0 := by
  rw [h.φ_stable (Nat.zero_le n) (Or.inr (h.not_inBall_of_large hp))]
  obtain ⟨L, _, hL⟩ := h.init
  rw [hL]
  refine phi₀_eq_zero L (Or.inr (Or.inr ?_))
  rcases hp with hp | hp
  · have : 1 < p 1 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 2)]
  · have : 1 < p 2 ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 1)]

theorem ψ_eq_zero {n : ℕ} {p : Pt 3} (hp : 1 < |p 1| ∨ 1 < |p 2|) : (S n).ψ p = 0 := by
  rw [h.ψ_stable (Nat.zero_le n) (Or.inr (h.not_inBall_of_large hp))]
  obtain ⟨L, _, hL⟩ := h.init
  rw [hL]; rfl

theorem suppX_φ (n : ℕ) : SuppX (S n).φ := fun _ hp =>
  h.φ_eq_zero (hp.imp (fun h1 => by linarith) fun h1 => by linarith)

theorem suppX_ψ (n : ℕ) : SuppX (S n).ψ := fun _ hp =>
  h.ψ_eq_zero (hp.imp (fun h1 => by linarith) fun h1 => by linarith)

/-- Nothing happens before the time `1/2`. -/
theorem φ_early {n : ℕ} {p : Pt 3} (hp : p 0 ≤ 1 / 2) : (S n).φ p = 0 := by
  rw [h.φ_stable (Nat.zero_le n) (Or.inl (by rw [h.b_zero]; linarith))]
  obtain ⟨L, _, hL⟩ := h.init
  rw [hL]; exact phi₀_eq_zero L (Or.inl hp)

theorem ψ_early {n : ℕ} {p : Pt 3} (hp : p 0 ≤ 1 / 2) : (S n).ψ p = 0 := by
  rw [h.ψ_stable (Nat.zero_le n) (Or.inl (by rw [h.b_zero]; linarith))]
  obtain ⟨L, _, hL⟩ := h.init
  rw [hL]; rfl

end Casc

end MHD
