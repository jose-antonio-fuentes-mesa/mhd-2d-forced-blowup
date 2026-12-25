/-
Section 9.5 of the paper: the new layer is real, `φ̃` is even and `ψ̃` is odd in `x`.
-/
import Mhd.Final.PropD

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

namespace Config

variable {C : Config k}

theorem El_conj (ℓ : ℤ) (Z : Prof) : C.El (-ℓ) (SF.conj Z) = SF.conj (C.El ℓ Z) := by
  rw [El, El]
  by_cases hℓ : ℓ = 0
  · rw [ite_eq_left hℓ, ite_eq_left (by omega), Ef, Xi_conj, lr_conj]; rfl
  · rw [ite_eq_right hℓ, ite_eq_right (by omega), Xl_conj, lrl_conj]

theorem El_rfl4 {Z : Prof} (h : PerT C.P Z) (ℓ : ℤ) : C.El (-ℓ) (rfl4 Z) = rfl4 (C.El ℓ Z) := by
  rw [El, El]
  by_cases hℓ : ℓ = 0
  · rw [ite_eq_left hℓ, ite_eq_left (by omega), Ef, Xi_rfl4 h, lr_rfl4]; rfl
  · rw [ite_eq_right hℓ, ite_eq_right (by omega), Xl_rfl4 _ h, lrl_rfl4]

theorem cjF_ElF (X : Fm) : cjF (C.ElF X) = C.ElF (cjF X) := ext_co fun i => by
  have h := El_conj (C := C) (barH i).2 (X.co (barH i))
  have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
  rw [e] at h
  rw [co_cjF, co_ElF, co_ElF, co_cjF, h]

theorem rfF_ElF {X : Fm} (hp : PerF C.P X) : rfF (C.ElF X) = C.ElF (rfF X) := ext_co fun i => by
  have h := El_rfl4 (C := C) (hp (barH i)) (barH i).2
  have e : -(barH i).2 = i.2 := by rw [barH_apply, neg_neg]
  rw [e] at h
  rw [co_rfF, co_ElF, co_ElF, co_rfF, h]

theorem conj_Aext (σ : SF ℝ ℝ) : SF.conj (C.Aext σ) = C.Aext σ := by
  rw [Aext, map_neg, map_mul, map_mul, conj_constR, conj_ofReal, conj_ofReal]

theorem rfl4_Aext (σ : SF ℝ ℝ) : rfl4 (C.Aext σ) = -C.Aext σ := by
  have h1 : rfl4 (X 2 * chi2 : SF (Pt 4) ℝ) = -(X 2 * chi2) := by
    have h2 : rfl4 (X 2 : SF (Pt 4) ℝ) = -X 2 := by
      ext p
      obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
      rw [rfl4_vec]; rfl
    rw [map_mul, h2, chi2, rfl4_cutz, neg_mul]
  have h3 : rfl4 (const (((C.Γ⁻¹ * C.ν : ℝ) : ℂ)) : Prof) = const (((C.Γ⁻¹ * C.ν : ℝ) : ℂ)) := rfl
  have h4 : rfl4 (rc (lift 0 σ) : Prof) = rc (lift 0 σ) := rfl
  rw [Aext, map_neg, map_mul, map_mul, h3, h4, rfl4_ofReal, h1, map_neg]; ring

end Config

/-! ### The change of variables and the symmetries -/

theorem gz_refl (C : Config k) (a : Fin 2) (t x y : ℝ) : C.gz a ![t, -x, -y] = -C.gz a ![t, x, y] := by
  change C.Λ * (C.psiiT a 0 t * -x + C.psiiT a 1 t * -y) = -(C.Λ * (C.psiiT a 0 t * x + C.psiiT a 1 t * y))
  ring

theorem rfl3_sh (C : Config k) (F : Prof) : rfl3 (C.sh F) = C.sh (rfl4 F) := by
  ext p
  obtain ⟨t, x, y, rfl⟩ := pt3_cases p
  rw [rfl3_vec]
  change F (fun i => C.gsh i ![t, -x, -y]) = rfl4 F (fun i => C.gsh i ![t, x, y])
  rw [rfl4_apply]
  congr 1
  have e2 : (fun i => C.gsl i ![t, -x, -y]) = Config.refl4 (fun i => C.gsl i ![t, x, y]) := by
    ext i
    fin_cases i
    · rfl
    · exact gz_refl C 0 t x y
    · exact gz_refl C 1 t x y
    · change (0 : ℝ) = -0; rw [neg_zero]
  ext i
  fin_cases i
  · rfl
  · exact gz_refl C 0 t x y
  · exact gz_refl C 1 t x y
  · change C.ν * C.YY 0 (fun i => C.gsl i ![t, -x, -y]) = -(C.ν * C.YY 0 (fun i => C.gsl i ![t, x, y]))
    rw [e2, C.YY_refl]; ring

theorem conj_sh (C : Config k) (F : Prof) : SF.conj (C.sh F) = C.sh (SF.conj F) := rfl

namespace LayerData

variable (D : LayerData k)

/-- The symmetries of the profiles. -/
theorem sym_prof : ∀ᶠ C in ev k, (SF.conj (D.Phi C) = D.Phi C ∧ rfl4 (D.Phi C) = D.Phi C) ∧
    (SF.conj (D.AA C) = D.AA C ∧ rfl4 (D.AA C) = -D.AA C) ∧ SF.conj (D.Er C) = D.Er C ∧ rfl4 (D.Er C) = D.Er C := by
  filter_upwards [D.h2.sym] with C hs
  have hS := D.h1.sym
  have hz := D.h1.inX.supZ C
  have hp := D.h1.inX.perZ C
  have r0 : rfl4 (rc (lift 0 C.etb) : Prof) = rc (lift 0 C.etb) := rfl
  have b1 := Config.Bo_conj (C := C) hz
  have b2 := Config.Bo_rfl4 (C := C) hp hz
  rw [hS.conjZ] at b1
  rw [hS.rflZ] at b2
  have f1 : C.Ef (D.Z C) = SF.conj (C.Ef (D.Z C)) := by
    have h := Config.El_conj (C := C) 0 (D.Z C)
    rw [hS.conjZ] at h
    simpa [Config.El] using h
  have f2 : C.Ef (D.Z C) = rfl4 (C.Ef (D.Z C)) := by
    have h := Config.El_rfl4 (C := C) hp 0
    rw [hS.rflZ] at h
    simpa [Config.El] using h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Phi, map_add, map_mul, conj_ofReal, ← b1, Config.conj_Ev C.conj_wP, Config.cjF_BF (D.h2.cl.zZ C), hs.cZ]
  · rw [Phi, map_add, map_mul, r0, ← b2, Config.rfl4_Ev C.rfl4_wP, Config.rfF_BF (D.h2.cl.zZ C) (D.h2.cl.perZ C), hs.rZ]
  · rw [AA, map_add, map_add, map_mul, conj_ofReal, hS.conjA, Config.conj_Aext, Config.conj_Ev C.conj_wP, hs.cA]
  · rw [AA, map_add, map_add, map_mul, r0, hS.rflA, Config.rfl4_Aext, Config.rfl4_Ev C.rfl4_wP, hs.rA, map_neg]; ring
  · rw [Er, map_add, map_mul, conj_ofReal, ← f1, Config.conj_Ev C.conj_wP, Config.cjF_ElF, hs.cZ]
  · rw [Er, map_add, map_mul, r0, ← f2, Config.rfl4_Ev C.rfl4_wP, Config.rfF_ElF (D.h2.cl.perZ C), hs.rZ]

theorem conj_c3 (c : ℝ) : SF.conj (const (c : ℂ) : SF3 ℂ) = const (c : ℂ) := by
  rw [conj_const, Complex.conj_ofReal]

theorem rfl3_c3 (c : ℂ) : rfl3 (const c : SF3 ℂ) = const c := rfl

/-- **The new layer is real, and has the parities of a pump.** -/
theorem sym_layer : ∀ᶠ C in ev k, (SF.conj (D.phif C) = D.phif C ∧ rfl3 (D.phif C) = D.phif C) ∧
    SF.conj (D.psif C) = D.psif C ∧ rfl3 (D.psif C) = -D.psif C := by
  filter_upwards [D.sym_prof] with C h
  obtain ⟨⟨p1, p2⟩, ⟨a1, a2⟩, e1, e2⟩ := h
  have hE := (D.sz_Er C).supX
  have c1 : SF.conj (etf3 C) = etf3 C := conj_ofReal _
  have c2 : rfl3 (etf3 C) = etf3 C := rfl
  have x1 : SF.conj (rc chi2 : Prof) = rc chi2 := conj_ofReal _
  have x2 : rfl4 (rc chi2 : Prof) = rc chi2 := by rw [rfl4_ofReal, chi2, rfl4_cutz]
  have n1 : SF.conj (newt (C.sh (D.Er C))) = newt (C.sh (D.Er C)) := by rw [← newt_conj hE, conj_sh, e1]
  have n2 : rfl3 (newt (C.sh (D.Er C))) = newt (C.sh (D.Er C)) := by rw [← newt_rfl3 hE, rfl3_sh, e2]
  have g1 : SF.conj (D.Gf C) = D.Gf C := by
    rw [Gf, phi2, phi1, vc, map_mul, map_sub, map_mul, map_mul, map_mul, c1, conj_c3, conj_c3, conj_sh, conj_sh, p1, x1, n1]
  have g2 : rfl3 (D.Gf C) = D.Gf C := by
    rw [Gf, phi2, phi1, vc, map_mul, map_sub, map_mul, map_mul, map_mul, c2, rfl3_c3, rfl3_c3, rfl3_sh, rfl3_sh, p2, x2, n2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := conj_Mol (ε := epsM (qq k) C) (R₂ k) (D.Gf C)
    rw [g1] at h1; exact h1
  · have h1 := rfl3_Mol (ε := epsM (qq k) C) (R₂ k) (D.Gf C)
    rw [g2] at h1; exact h1
  · rw [psif, psi1, map_mul, map_mul, c1, conj_c3, conj_sh, a1]
  · rw [psif, psi1, map_mul, map_mul, c2, rfl3_c3, rfl3_sh, a2, map_neg]; ring

end LayerData

end MHD
