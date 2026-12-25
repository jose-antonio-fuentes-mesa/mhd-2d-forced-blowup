/-
Section 3 of the paper: the parameters, the configurations, and the meaning of "eventually".

A configuration contains a pump and also the data provided by Lemma 4.1 (the matrix `Ψ` and the times
`τ_j`), so that all the objects of the construction are functions of the configuration.
-/
import Mhd.Skeleton.Pump

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-! ### The integers (3.1), which depend only on `k` -/

/-- `q = 1000 (k + 2)`. -/
@[irreducible] def qq (k : ℕ) : ℕ := 1000 * (k + 2)
/-- `R₁ = q (k + 1)`, the order to which the equations of the layer are solved. -/
@[irreducible] def R₁ (k : ℕ) : ℕ := qq k * (k + 1)
/-- `R₂ = q (k + 5)`, the order of the mollifier. -/
@[irreducible] def R₂ (k : ℕ) : ℕ := qq k * (k + 5)
/-- `J = q (k + 6)`; `J + 1` is the number of terms in the approximate inverses of the Laplacian. -/
@[irreducible] def JJ (k : ℕ) : ℕ := qq k * (k + 6)

theorem qq_eq (k : ℕ) : qq k = 1000 * (k + 2) := by unfold qq; rfl
theorem R₁_eq (k : ℕ) : R₁ k = qq k * (k + 1) := by unfold R₁; rfl
theorem R₂_eq (k : ℕ) : R₂ k = qq k * (k + 5) := by unfold R₂; rfl
theorem JJ_eq (k : ℕ) : JJ k = qq k * (k + 6) := by unfold JJ; rfl

/-- The number of cycles of amplification, `N = ⌈2 Q₁ q² / c⌉`. -/
@[irreducible] def NN (k Q₁ : ℕ) (c : ℝ) : ℕ := ⌈2 * Q₁ * (qq k : ℝ) ^ 2 / c⌉₊

/-- The entries of `D(t) = ∇u(t, 0)`, `u = ∇^⊥φ`, as functions of time. -/
def Dmat (φ : SF3 ℝ) (i j : Fin 2) : SF ℝ ℝ :=
  comp org (contDiff_pi.2 fun i => by fin_cases i <;> [exact contDiff_id; exact contDiff_const; exact contDiff_const])
    (!![-(pd 1 (pd 2 φ)), -(pd 2 (pd 2 φ)); pd 1 (pd 1 φ), pd 1 (pd 2 φ)] i j)

/-- The conclusions of Lemma 4.1 for the times `ta, τ₀, …, τ_{2N}, tb` and the matrix `Ψ`. -/
structure LinFlow (L c : ℝ) (N : ℕ) (t₀ t₁ : ℝ) (φ : SF3 ℝ) (ta tb : ℝ) (τ : ℕ → ℝ)
    (Ψ : Fin 2 → Fin 2 → SF ℝ ℝ) : Prop where
  t₀_lt : t₀ < ta
  lt_t₁ : tb < t₁
  /-- (i) -/
  ode : ∀ t ∈ Icc ta tb, ∀ i j, d1 (Ψ i j) t = ∑ l, Dmat φ i l t * Ψ l j t
  init : ∀ i j, Ψ i j (τ (2 * N)) = if i = j then 1 else 0
  bound : ∀ t i j, |Ψ i j t| ≤ L
  det : ∀ t, Ψ 0 0 t * Ψ 1 1 t - Ψ 0 1 t * Ψ 1 0 t = 1
  /-- (ii) -/
  gap_a : ta + 1 / L ≤ τ 0
  gap : ∀ j < 2 * N, τ j + 1 / L ≤ τ (j + 1)
  gap_b : τ (2 * N) + 1 / L ≤ tb
  length : tb - ta ≤ 4 * N + 6
  /-- (iii), where `κ = Ψ₂₂² + Ψ₁₂²` is the square of the length of the first row of `Ψ⁻¹` -/
  ratio₁ : ∀ i < N, L ^ c / 2 * (Ψ 1 1 (τ (2 * i + 1)) ^ 2 + Ψ 0 1 (τ (2 * i + 1)) ^ 2) ≤
    Ψ 1 1 (τ (2 * i)) ^ 2 + Ψ 0 1 (τ (2 * i)) ^ 2
  ratio₂ : ∀ i < N, L ^ c / 2 * (Ψ 1 1 (τ (2 * i + 1)) ^ 2 + Ψ 0 1 (τ (2 * i + 1)) ^ 2) ≤
    Ψ 1 1 (τ (2 * i + 2)) ^ 2 + Ψ 0 1 (τ (2 * i + 2)) ^ 2

/-- A configuration: `Q₁ ≥ 20`, `c ∈ (0, 1]`, a pump of type `(L; c, 4N + 6, m)` with `e^{N+1} ≤ L`,
and the data of Lemma 4.1. -/
structure Config (k : ℕ) where
  Q₁ : ℕ
  c : ℝ
  L : ℝ
  m : ℕ
  t₀ : ℝ
  t₁ : ℝ
  φ : SF3 ℝ
  ψ : SF3 ℝ
  ta : ℝ
  tb : ℝ
  τ : ℕ → ℝ
  Ψ : Fin 2 → Fin 2 → SF ℝ ℝ
  hQ₁ : 20 ≤ Q₁
  c_pos : 0 < c
  c_le : c ≤ 1
  hL : 2 ≤ L
  expN : Real.exp (NN k Q₁ c + 1) ≤ L
  pump : IsPump L c (4 * NN k Q₁ c + 6) m t₀ t₁ φ ψ
  lin : LinFlow L c (NN k Q₁ c) t₀ t₁ φ ta tb τ Ψ

namespace Config

variable {k : ℕ} (C : Config k)

/-! ### The scales (3.2) -/

/-- The number of cycles. -/
def N : ℕ := NN k C.Q₁ C.c
/-- `Λ = L^{Q₁}`. -/
@[irreducible] def Λ : ℝ := C.L ^ C.Q₁
/-- `λ = Λ^q`. -/
@[irreducible] def lam : ℝ := C.Λ ^ qq k
/-- `ν = λ/Λ = Λ^{q-1}`. -/
@[irreducible] def ν : ℝ := C.Λ ^ (qq k - 1)
/-- The period `P = 8L` of the profiles. -/
@[irreducible] def P : ℝ := 8 * C.L
/-- `Γ = Λ^200`. -/
@[irreducible] def Γ : ℝ := C.Λ ^ 200
/-- `μ = Λ^{-16}`. -/
@[irreducible] def μ : ℝ := (C.Λ ^ 16)⁻¹
/-- `r = Λ^{-28}`. -/
@[irreducible] def r : ℝ := (C.Λ ^ 28)⁻¹
/-- The time `t_B = τ_{2N}` of the collision. -/
def tB : ℝ := C.τ (2 * C.N)

theorem Λ_eq : C.Λ = C.L ^ C.Q₁ := by unfold Λ; rfl
theorem lam_eq : C.lam = C.Λ ^ qq k := by unfold lam; rfl
theorem ν_eq : C.ν = C.Λ ^ (qq k - 1) := by unfold ν; rfl
theorem P_eq : C.P = 8 * C.L := by unfold P; rfl
theorem Γ_eq : C.Γ = C.Λ ^ 200 := by unfold Γ; rfl
theorem μ_eq : C.μ = (C.Λ ^ 16)⁻¹ := by unfold μ; rfl
theorem r_eq : C.r = (C.Λ ^ 28)⁻¹ := by unfold r; rfl

theorem L_pos : 0 < C.L := by linarith [C.hL]
theorem one_le_L : 1 ≤ C.L := by linarith [C.hL]
theorem Λ_pos : 0 < C.Λ := by rw [Λ_eq]; exact pow_pos C.L_pos _
theorem one_le_Λ : 1 ≤ C.Λ := by rw [Λ_eq]; exact one_le_pow₀ C.one_le_L
theorem ν_pos : 0 < C.ν := by rw [ν_eq]; exact pow_pos C.Λ_pos _
theorem lam_pos : 0 < C.lam := by rw [lam_eq]; exact pow_pos C.Λ_pos _
theorem Γ_pos : 0 < C.Γ := by have := C.Λ_pos; rw [Γ_eq]; positivity
theorem P_pos : 0 < C.P := by rw [P_eq]; linarith [C.L_pos]
theorem μ_pos : 0 < C.μ := by have := C.Λ_pos; rw [μ_eq]; positivity
theorem r_pos : 0 < C.r := by have := C.Λ_pos; rw [r_eq]; positivity

theorem _root_.MHD.qq_ge (k : ℕ) : 2000 ≤ qq k := by rw [qq_eq]; omega

theorem Λν : C.Λ * C.ν = C.lam := by
  have h := qq_ge k
  rw [ν_eq, lam_eq, ← pow_succ', Nat.sub_add_cancel (by omega)]

theorem L_pow_le_Λ {n : ℕ} (h : n ≤ C.Q₁) : C.L ^ n ≤ C.Λ := by
  rw [Λ_eq]; exact pow_le_pow_right₀ C.one_le_L h

theorem L20_le_Λ : C.L ^ 20 ≤ C.Λ := C.L_pow_le_Λ C.hQ₁

end Config

/-! ### Eventually (Definition 3.1) -/

variable {k : ℕ}

/-- The filter of the sets of configurations that contain all the configurations with
`Q₁ ≥ Q̄`, `m ≥ m₀(Q₁, c)`, `L ≥ L₀(Q₁, c)`, for some `Q̄, m₀, L₀`. -/
def ev (k : ℕ) : Filter (Config k) where
  sets := {S | ∃ Qb : ℕ, ∀ Q₁ ≥ Qb, ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ (m₀ : ℕ) (L₀ : ℝ),
    ∀ C : Config k, C.Q₁ = Q₁ → C.c = c → m₀ ≤ C.m → L₀ ≤ C.L → C ∈ S}
  univ_sets := ⟨0, fun _ _ _ _ _ => ⟨0, 0, fun _ _ _ _ _ => mem_univ _⟩⟩
  sets_of_superset := by
    rintro S S' ⟨Qb, h⟩ hS
    refine ⟨Qb, fun Q₁ hQ c h0 h1 => ?_⟩
    obtain ⟨m₀, L₀, h2⟩ := h Q₁ hQ c h0 h1
    exact ⟨m₀, L₀, fun C a b d e => hS (h2 C a b d e)⟩
  inter_sets := by
    rintro S S' ⟨Qb, h⟩ ⟨Qb', h'⟩
    refine ⟨max Qb Qb', fun Q₁ hQ c h0 h1 => ?_⟩
    obtain ⟨m₀, L₀, h2⟩ := h Q₁ ((le_max_left _ _).trans hQ) c h0 h1
    obtain ⟨m₀', L₀', h2'⟩ := h' Q₁ ((le_max_right _ _).trans hQ) c h0 h1
    exact ⟨max m₀ m₀', max L₀ L₀', fun C a b d e =>
      ⟨h2 C a b ((le_max_left _ _).trans d) ((le_max_left _ _).trans e),
        h2' C a b ((le_max_right _ _).trans d) ((le_max_right _ _).trans e)⟩⟩

theorem mem_ev {S : Set (Config k)} : S ∈ ev k ↔ ∃ Qb : ℕ, ∀ Q₁ ≥ Qb, ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∃ (m₀ : ℕ) (L₀ : ℝ), ∀ C : Config k, C.Q₁ = Q₁ → C.c = c → m₀ ≤ C.m → L₀ ≤ C.L → C ∈ S :=
  Iff.rfl

theorem ev_Q (n : ℕ) : ∀ᶠ C in ev k, n ≤ C.Q₁ :=
  mem_ev.2 ⟨n, fun Q₁ hQ _ _ _ => ⟨0, 0, fun C h _ _ _ => by simpa [h] using hQ⟩⟩

theorem ev_m (f : ℕ → ℝ → ℕ) : ∀ᶠ C in ev k, f C.Q₁ C.c ≤ C.m :=
  mem_ev.2 ⟨0, fun Q₁ _ c _ _ => ⟨f Q₁ c, 0, fun C h1 h2 h3 _ => by simpa [h1, h2] using h3⟩⟩

/-- (E2): eventually `L` is larger than any function of `Q₁` and `c`. -/
theorem ev_L (f : ℕ → ℝ → ℝ) : ∀ᶠ C in ev k, f C.Q₁ C.c ≤ C.L :=
  mem_ev.2 ⟨0, fun Q₁ _ c _ _ => ⟨0, f Q₁ c, fun C h1 h2 _ h3 => by simpa [h1, h2] using h3⟩⟩

theorem ev_const_le_L (a : ℝ) : ∀ᶠ C in ev k, a ≤ C.L := ev_L fun _ _ => a

/-- (E2): eventually `L^n ≤ Λ`. -/
theorem ev_L_pow_le_Λ (n : ℕ) : ∀ᶠ C in ev k, C.L ^ n ≤ C.Λ := by
  filter_upwards [ev_Q n] with C hC using C.L_pow_le_Λ hC

/-- (E3): `e^{-c₀ L}` is eventually smaller than any power of `Λ⁻¹`. -/
theorem ev_exp_le {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℕ) :
    ∀ᶠ C in ev k, Real.exp (-(c₀ * C.L)) ≤ (C.Λ ^ n)⁻¹ := by
  have key : ∀ j : ℕ, ∃ L₀ : ℝ, ∀ L ≥ L₀, L ^ j ≤ Real.exp (c₀ * L) := by
    intro j
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.const_mul_atTop hc₀ : Tendsto (fun L => c₀ * L) atTop atTop)
    have h2 : (0 : ℝ) < c₀ ^ j := pow_pos hc₀ j
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds h2))
    refine ⟨L₀, fun L hL => ?_⟩
    have h3 : (c₀ * L) ^ j * Real.exp (-(c₀ * L)) < c₀ ^ j := hL₀ L hL
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_pow] at h3
    exact (lt_of_mul_lt_mul_left h3 h2.le).le
  choose L₀ hL₀ using key
  filter_upwards [ev_L fun Q₁ _ => L₀ (Q₁ * n)] with C hC
  rw [Real.exp_neg, Config.Λ_eq, ← pow_mul]
  exact inv_anti₀ (pow_pos C.L_pos _) (hL₀ _ _ hC)

end MHD
