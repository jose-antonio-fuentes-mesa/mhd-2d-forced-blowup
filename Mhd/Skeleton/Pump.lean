/-
Section 2 of the paper: stream functions, pumps and the statement of the one-step proposition.

Functions of `(t, x₁, x₂)` are elements of `SF (Pt 3) ℝ`; the variable number `0` is the time.
Derivatives `∂ₜ^i ∂ₓ^α` are words in the three partial derivatives (their order does not matter).
-/
import Mhd.Calc.Integral

open Set
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- Smooth functions of `(t, x₁, x₂)`. -/
abbrev SF3 (𝕜 : Type*) [RCLike 𝕜] := SF (Pt 3) 𝕜

section Operators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Laplacian in `x`. -/
def lap (a : SF3 𝕜) : SF3 𝕜 := pd 1 (pd 1 a) + pd 2 (pd 2 a)

/-- The Poisson bracket `{a, b} = ∂₁a ∂₂b - ∂₂a ∂₁b`. -/
def br (a b : SF3 𝕜) : SF3 𝕜 := pd 1 a * pd 2 b - pd 2 a * pd 1 b

/-- `F[φ, ψ] = ∂ₜΔφ + {φ, Δφ} - {ψ, Δψ}`, the force in the equation of the vorticity, (2.1). -/
def FF (φ ψ : SF3 𝕜) : SF3 𝕜 := pd 0 (lap φ) + br φ (lap φ) - br ψ (lap ψ)

/-- `G[φ, ψ] = ∂ₜψ + {φ, ψ}`, the force in the equation of the magnetic potential, (2.1). -/
def GG (φ ψ : SF3 𝕜) : SF3 𝕜 := pd 0 ψ + br φ ψ

end Operators

/-- The origin of the plane at time `t`. -/
def org (t : ℝ) : Pt 3 := ![t, 0, 0]

/-- The function `d` of (2.2): `Ω d = ∂₂²φ(t, 0)`. -/
def strainD (φ : SF3 ℝ) (Ω t : ℝ) : ℝ := Ω⁻¹ * pd 2 (pd 2 φ) (org t)

/-- The function `ε₁` of (2.2): `Ω ε₁ = -∂₁∂₂φ(t, 0)`. -/
def strainE₁ (φ : SF3 ℝ) (Ω t : ℝ) : ℝ := -(Ω⁻¹ * pd 1 (pd 2 φ) (org t))

/-- The function `ε₂` of (2.2): `Ω (1 + ε₂) = ∂₁²φ(t, 0)`. -/
def strainE₂ (φ : SF3 ℝ) (Ω t : ℝ) : ℝ := Ω⁻¹ * pd 1 (pd 1 φ) (org t) - 1

/-- Properties (B3) and (B4) of Definition 2.2 on the interval `[t₀, t₁]`: the velocity gradient
`∇u(t, 0)`, `u = ∇^⊥φ`, is `Ω (ε₁, -d; 1 + ε₂, -ε₁)`, with bounds that say that the particles near the
origin turn along elongated ellipses, and make many turns. -/
structure Rotates (φ : SF3 ℝ) (t₀ t₁ L c M Ω : ℝ) : Prop where
  Ω_pos : 0 < Ω
  Ω_le : Ω ≤ L
  d_ge : ∀ t ∈ Icc t₀ t₁, L⁻¹ ≤ strainD φ Ω t
  d_le : ∀ t ∈ Icc t₀ t₁, strainD φ Ω t ≤ L ^ (-c)
  e₁_le : ∀ t ∈ Icc t₀ t₁, |strainE₁ φ Ω t| ≤ √(strainD φ Ω t) / 100
  e₂_le : ∀ t ∈ Icc t₀ t₁, |strainE₂ φ Ω t| ≤ 1 / 100
  d'_le : ∀ t ∈ Icc t₀ t₁, |deriv (strainD φ Ω) t| ≤ Ω * strainD φ Ω t ^ (3 / 2 : ℝ) / 100
  turn : ∀ t ∈ Icc t₀ t₁, 1 ≤ Ω * √(strainD φ Ω t)
  turns : M ≤ ∫ t in t₀..t₁, Ω * √(strainD φ Ω t)

/-- The point `x = (x₁, x₂)` is in the closed ball of radius `ρ` centred at the origin. -/
def InBall (ρ : ℝ) (p : Pt 3) : Prop := p 1 ^ 2 + p 2 ^ 2 ≤ ρ ^ 2

theorem InBall.mono {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') {p : Pt 3} (hp : InBall ρ p) :
    InBall ρ' p := le_trans hp (by gcongr)

/-- `a(t, -x) = a(t, x)`. -/
def EvenX (a : SF3 ℝ) : Prop := ∀ t x y : ℝ, a ![t, -x, -y] = a ![t, x, y]

/-- `a(t, -x) = -a(t, x)`. -/
def OddX (a : SF3 ℝ) : Prop := ∀ t x y : ℝ, a ![t, -x, -y] = -a ![t, x, y]

/-- **Definition 2.2.** The pair `(φ, ψ)` is a pump of type `(L; c, M, m)` on `[t₀, t₁]`. -/
structure IsPump (L c M : ℝ) (m : ℕ) (t₀ t₁ : ℝ) (φ ψ : SF3 ℝ) : Prop where
  lt : t₀ < t₁
  /-- (B0) -/
  even : EvenX φ
  odd : OddX ψ
  /-- (B1) -/
  core_ψ : ∀ p : Pt 3, p 0 ∈ Icc t₀ t₁ → InBall (1 / L) p → ψ p = 0
  core_φ : ∃ w : ℝ, 0 ≤ w ∧ ∀ p : Pt 3, p 0 ∈ Icc t₀ t₁ → InBall (1 / L) p → lap φ p = w
  /-- (B2) -/
  bounds : ∀ w : List (Fin 3), w.length ≤ m → (∃ i ∈ w, i ≠ 0) →
    ∀ p : Pt 3, p 0 ∈ Icc t₀ t₁ → InBall (1 / L) p → |pdw w φ p| ≤ L ^ (2 * w.length)
  /-- (B3), (B4) -/
  rot : ∃ Ω, Rotates φ t₀ t₁ L c M Ω

/-- The conclusions of Proposition 2.3 for the new layer `(φ', ψ')` (in the paper `φ̃, ψ̃`) added to
the pump `(φ, ψ)`, with the new times `t₀', t₁'` and the new scale `lam = L^Q`. -/
structure IsLayer (k : ℕ) (c' : ℝ) (A : ℕ → ℝ) (L lam t₀ t₁ : ℝ) (φ ψ : SF3 ℝ)
    (t₀' t₁' : ℝ) (φ' ψ' : SF3 ℝ) : Prop where
  t₀_lt : t₀ < t₀'
  t_lt : t₀' < t₁'
  t₁_le : t₁' ≤ t₁
  len : t₁' - t₀' ≤ L⁻¹
  supp_φ : tsupport (⇑φ') ⊆ {p | t₀ < p 0 ∧ InBall (1 / (4 * L)) p}
  supp_ψ : tsupport (⇑ψ') ⊆ {p | t₀ < p 0 ∧ InBall (1 / (4 * L)) p}
  even : EvenX φ'
  odd : OddX ψ'
  /-- (a), forces -/
  forces : ∀ w : List (Fin 3), w.length ≤ k → ∀ p : Pt 3, p 0 ≤ t₁' →
    |pdw w (FF (φ + φ') (ψ + ψ') - FF φ ψ) p| + |pdw w (GG (φ + φ') (ψ + ψ') - GG φ ψ) p| ≤ L⁻¹
  /-- (b), size -/
  size_φ : ∀ w : List (Fin 3), 1 ≤ w.length → ∀ p : Pt 3, p 0 ≤ t₁' →
    |pdw w φ' p| ≤ A w.length * lam ^ ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ))
  size_ψ : ∀ w : List (Fin 3), 1 ≤ w.length → w.length ≤ 2 → ∀ p : Pt 3, p 0 ≤ t₁' →
    |pdw w ψ' p| ≤ A w.length * lam ^ ((1 + 1 / (k : ℝ)) * w.length - 2 + 1 / (k : ℝ))
  /-- (c), new pump -/
  core_ψ : ∀ p : Pt 3, p 0 ∈ Icc t₀' t₁' → InBall (1 / lam) p → ψ' p = 0
  core_φ : ∃ w : ℝ, L < w ∧ ∀ p : Pt 3, p 0 ∈ Icc t₀' t₁' → InBall (1 / lam) p → lap φ' p = w
  rot : ∃ Ω, Rotates (φ + φ') t₀' t₁' lam c' L Ω
  /-- (d), current -/
  current : ∀ t ∈ Icc t₀' t₁', ∃ p : Pt 3, p 0 = t ∧ ¬ InBall (1 / lam) p ∧ L ≤ |lap ψ' p|

/-- **Statement of Proposition 2.3 (one step)** for the integer `k`. -/
def OneStep (k : ℕ) : Prop :=
  ∃ (Q : ℕ) (c' : ℝ), k ≤ Q ∧ 0 < c' ∧ c' ≤ 1 ∧
    ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∃ (M Lstar : ℝ) (m : ℕ) (A : ℕ → ℝ), 0 ≤ M ∧ 2 ≤ Lstar ∧
        ∀ (L t₀ t₁ : ℝ) (φ ψ : SF3 ℝ), Lstar ≤ L → IsPump L c M m t₀ t₁ φ ψ →
          ∃ (t₀' t₁' : ℝ) (φ' ψ' : SF3 ℝ), IsLayer k c' A L (L ^ Q) t₀ t₁ φ ψ t₀' t₁' φ' ψ'

end MHD
