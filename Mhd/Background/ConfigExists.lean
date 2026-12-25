/-
Every pump with `L` large enough belongs to a configuration.
-/
import Mhd.Background.LinearFlow

noncomputable section

namespace MHD

open SF

theorem exists_config {k Q₁ m : ℕ} {c L t₀ t₁ : ℝ} {φ ψ : SF3 ℝ} (hQ : 20 ≤ Q₁) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hL : 2 ≤ L) (hN : Real.exp (NN k Q₁ c + 1) ≤ L)
    (h : IsPump L c (4 * NN k Q₁ c + 6) m t₀ t₁ φ ψ) :
    ∃ C : Config k, C.Q₁ = Q₁ ∧ C.c = c ∧ C.L = L ∧ C.m = m ∧ C.t₀ = t₀ ∧ C.t₁ = t₁ ∧ C.φ = φ ∧
      C.ψ = ψ := by
  obtain ⟨Ω, hΩ⟩ := h.rot
  obtain ⟨ta, tb, τ, Ψ, hlin⟩ := exists_linFlow hL hc0 hN h.lt hΩ
  exact ⟨⟨Q₁, c, L, m, t₀, t₁, φ, ψ, ta, tb, τ, Ψ, hQ, hc0, hc1, hL, hN, h, hlin⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MHD
