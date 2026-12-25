/-
Identities for the bracket and the Laplacian built from two commuting derivations of a commutative
ring: the algebraic part of Lemma 5.2 of the paper.
-/
import Mathlib

noncomputable section

namespace MHD

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The bracket `[F, K] = d₁F d₂K - d₂F d₁K`. -/
def brD (d₁ d₂ : Derivation R A A) (F K : A) : A := d₁ F * d₂ K - d₂ F * d₁ K

/-- The Laplacian `G^{ab} d_a d_b`. -/
def lapD (d₁ d₂ : Derivation R A A) (g₁₁ g₁₂ g₂₂ : A) (F : A) : A :=
  g₁₁ * d₁ (d₁ F) + 2 * g₁₂ * d₁ (d₂ F) + g₂₂ * d₂ (d₂ F)

/-- The quadratic expressions `𝒬^{bi}(F, K) = ε^{ab} G^{il} (d_aF d_lK + d_aK d_lF)`; here `d` is `d₁` for
`b = 2` (with the sign `+`) and `d₂` for `b = 1` (with the sign `-`), and `g, g'` are `G^{i1}, G^{i2}`. -/
def quadD (d d₁ d₂ : Derivation R A A) (g g' : A) (F K : A) : A :=
  g * (d F * d₁ K + d K * d₁ F) + g' * (d F * d₂ K + d K * d₂ F)

variable {d₁ d₂ : Derivation R A A} {g₁₁ g₁₂ g₂₂ : A}

/-- (5.7): the bracket is a divergence. -/
theorem brD_eq_div (hc : ∀ x, d₁ (d₂ x) = d₂ (d₁ x)) (F K : A) :
    brD d₁ d₂ F K = d₂ (d₁ F * K) - d₁ (d₂ F * K) := by
  simp only [brD, Derivation.leibniz, smul_eq_mul, hc]
  ring

theorem brD_comm (F K : A) : brD d₁ d₂ F K = -brD d₁ d₂ K F := by simp only [brD]; ring

/-- (5.8): `[F, 𝓛K] + [K, 𝓛F]` is a sum of second derivatives. -/
theorem brD_lapD_eq (hc : ∀ x, d₁ (d₂ x) = d₂ (d₁ x)) (h1 : d₁ g₁₁ = 0) (h2 : d₂ g₁₁ = 0)
    (h3 : d₁ g₁₂ = 0) (h4 : d₂ g₁₂ = 0) (h5 : d₁ g₂₂ = 0) (h6 : d₂ g₂₂ = 0) (F K : A) :
    brD d₁ d₂ F (lapD d₁ d₂ g₁₁ g₁₂ g₂₂ K) + brD d₁ d₂ K (lapD d₁ d₂ g₁₁ g₁₂ g₂₂ F) =
      d₂ (d₁ (quadD d₁ d₁ d₂ g₁₁ g₁₂ F K)) + d₂ (d₂ (quadD d₁ d₁ d₂ g₁₂ g₂₂ F K)) -
        d₁ (d₁ (quadD d₂ d₁ d₂ g₁₁ g₁₂ F K)) - d₁ (d₂ (quadD d₂ d₁ d₂ g₁₂ g₂₂ F K)) := by
  have two1 : d₁ (2 : A) = 0 := by
    have := d₁.map_natCast 2; simpa using this
  have two2 : d₂ (2 : A) = 0 := by
    have := d₂.map_natCast 2; simpa using this
  simp only [brD, lapD, quadD, map_add, Derivation.leibniz, smul_eq_mul, h1, h2, h3, h4, h5, h6,
    two1, two2, mul_zero, add_zero, hc]
  ring

end MHD
