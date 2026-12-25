/-
Lemma 8.3 of the paper: the linear part of the equations for the components with `ℓ ≠ 0`.
-/
import Mhd.Stage2.Frozen
import Mhd.Stage2.LineAll

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- The part of the linearised equation for the vorticity which contains the component `i = (j, ℓ)`,
for the base flow `Zb`. -/
def Config.LZl (C : Config k) (Zb : Prof) (i : ℕ × ℤ) (ξ : Prof) : Prof :=
  C.trl i ξ + const ((C.Γ : ℝ) : ℂ) *
    ((C.dd 0 (C.Bo Zb) * C.dl i.2 1 ξ - C.dd 1 (C.Bo Zb) * C.dl i.2 0 ξ) +
      (C.dl i.2 0 (C.Bl i.2 ξ) * C.dd 1 Zb - C.dl i.2 1 (C.Bl i.2 ξ) * C.dd 0 Zb))

/-- The part of the linearised equation for the potential, for a component without magnetic part. -/
def Config.LAl (C : Config k) (Ab : Prof) (ℓ : ℤ) (ξ : Prof) : Prof :=
  const ((C.Γ : ℝ) : ℂ) * (C.dl ℓ 0 (C.Bl ℓ ξ) * C.dd 1 Ab - C.dl ℓ 1 (C.Bl ℓ ξ) * C.dd 0 Ab)

theorem Config.trl_eq (C : Config k) (i : ℕ × ℤ) (F : Prof) : C.trl i F =
    C.tr F + (const (((i.1 : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) +
      const (C.ik i.2) * rc (const C.ν * C.ee 1)) * F := rfl

theorem VanK.tr {C : Config k} {F : Prof} (h : VanK C F) : VanK C (C.tr F) := by
  rw [Config.tr_eq]
  exact (((h.pd 0).add ((h.pd 1).mul_left _)).add ((h.pd 2).mul_left _)).add ((h.pd 3).mul_left _)
theorem VanC.tr {C : Config k} {F : Prof} (h : VanC C F) : VanC C (C.tr F) := by
  rw [Config.tr_eq]
  exact (((h.pd 0).add ((h.pd 1).mul_left _)).add ((h.pd 2).mul_left _)).add ((h.pd 3).mul_left _)
theorem VanK.trl {C : Config k} {F : Prof} (h : VanK C F) (i : ℕ × ℤ) : VanK C (C.trl i F) :=
  h.tr.add (h.mul_left _)
theorem VanC.trl {C : Config k} {F : Prof} (h : VanC C F) (i : ℕ × ℤ) : VanC C (C.trl i F) :=
  h.tr.add (h.mul_left _)

theorem Config.slow_νe1 (C : Config k) : Slow (rc (const C.ν * C.ee 1) : Prof) := by
  rw [Slow, pd_ofReal, Config.ee, adz]
  simp only [pd_mul, map_add, pd_const, Config.pd3_vh, pd_comm 3 0, pd_comm 3 1, pd_comm 3 2, Config.pd3_YY,
    map_zero, mul_zero, add_zero]

theorem Config.rfl4_ee1 (C : Config k) : rfl4 (const C.ν * C.ee 1) = -(const C.ν * C.ee 1) := by
  have h1 := pd_rfl4_ne (C.YY 1) (i := 1) (by decide)
  have h2 := pd_rfl4_ne (C.YY 1) (i := 2) (by decide)
  have h0 := pd0_rfl4 (C.YY 1)
  rw [Config.rfl4_YY, map_neg] at h0 h1 h2
  have h1' := neg_injective h1
  have h2' := neg_injective h2
  have ec : rfl4 (const C.ν : SF (Pt 4) ℝ) = const C.ν := rfl
  rw [Config.ee, adz, map_mul, ec, map_add, map_add, map_mul, map_mul, Config.rfl4_vh, Config.rfl4_vh, ← h0,
    ← h1', ← h2']
  ring

theorem PerT.trl {C : Config k} {P : ℝ} {F : Prof} (h : PerT P F) (i : ℕ × ℤ) : PerT P (C.trl i F) :=
  h.tr.add (((Slow.const _).perT.add ((Slow.const _).mul C.slow_νe1).perT).mul h)

theorem redT_core {C : Config k} {θ : ℝ} (h : |θ| < C.L - 1) : redT C.P θ = θ :=
  redT_eq_self C.P_pos (by rw [C.P_eq]; linarith [C.L_pos])

/-- The periodic extension of a function that vanishes outside of the rings. -/
theorem VanK.per {C : Config k} {F : Prof} (h : VanK C F) (hp : PerOK C.P F) : VanK C (MHD.per C.P F) :=
  fun t x y θ hK hθ => by rw [per_vec hp, redT_core hK.2.2.2]; exact h t x y θ hK hθ

theorem vanK_WP (C : Config k) : VanK C (WP C) := fun t x y θ hK hθ => by
  rw [WP, per_vec (perOK5 C supT_wloc), redT_core hK.2.2.2]
  change ((d1 W0 θ : ℝ) : ℂ) = 0
  rw [d1_W0_zero (hθ.imp le_of_lt le_of_lt)]; simp

theorem isO_νe1 {J : Config k → Set ℝ} {s : ℕ} (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia) :
    IsO (fr4 J (s + 1)) (fun C => const C.ν * C.ee 1) (Wt (-3) one1) := (isO_ν_ee 1).mono_J hJ le_rfl

/-- The operators commute with the periodic extension. -/
theorem dl_per {C : Config k} {F : Prof} (h : PerOK C.P F) (ℓ : ℤ) (c : Fin 2) :
    C.dl ℓ c (MHD.per C.P F) = MHD.per C.P (C.dl ℓ c F) := by
  have h1 := (h.pd 3).mul_left (rc (C.ya c))
  have h2 := (h.pd (zi c)).mul_left (const ((C.ν⁻¹ : ℝ) : ℂ))
  have h3 := h.mul_left (const (C.ik ℓ) * rc (C.pa c))
  rw [Config.dl_eq, Config.dl_eq, Config.dd_eq, Config.dd_eq, per_add (h1.add h2) h3, per_add h1 h2,
    pd_per h, pd_per h, per_mul_per (C.slow_ya c).rc.perT (h.pd 3),
    per_mul_per (Slow.const _).perT (h.pd (zi c)), per_mul_per ((Slow.const _).mul (C.slow_pa c)).perT h]

theorem SupT.dl {C : Config k} {R : ℝ} {F : Prof} (h : SupT R F) (ℓ : ℤ) (c : Fin 2) :
    SupT R (C.dl ℓ c F) := by
  rw [Config.dl_eq, Config.dd_eq]
  exact (((h.pd 3).mul_left _).add ((h.pd (zi c)).mul_left _)).add (h.mul_left _)

/-- Near the rings the cut-off `κ₁` is equal to one. -/
theorem kB1_mul {C : Config k} (hL : 8 ≤ C.L) {F : Prof} (hT : SupT 5 F) (hZ : SupZ (1 / 4) F)
    (hv : VanK C F) {q : Pt 4} (hq : q 0 ∈ J2 C) (ℓ : ℤ) (c : Fin 2) :
    (kB1 C * C.dl ℓ c (MHD.per C.P F) : Prof) q = C.dl ℓ c (MHD.per C.P F) q := by
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  have hq' : t ∈ J2 C := hq
  have p1 := perOK5 C hT
  rw [dl_per p1]
  change czz _ * MHD.per C.P k4 _ * _ = _
  rw [per_vec (perOK5 C supT_k4), per_vec (perOK5 C (hT.dl ℓ c))]
  set θ' := redT C.P θ
  have hv' := fun h => vanK_all hL (hT.dl (C := C) ℓ c) (hZ.dl (C := C) ℓ c) (hv.dl ℓ c) (x := x) (y := y)
    (θ := θ') hq' h
  by_cases hxy : 1 / 4 < |x| ∨ 1 / 4 < |y|
  · rw [(hZ.dl (C := C) ℓ c) t x y θ' hxy, mul_zero]
  rw [not_or, not_lt, not_lt] at hxy
  by_cases h3 : |θ'| ≤ 3
  · have e : k4 ![t, x, y, θ'] = 1 := by
      change ((cut 3 4 θ' : ℝ) : ℂ) = 1
      rw [cut_eq_one (by norm_num) (by norm_num) h3]; simp
    rw [czz_one hxy.1 hxy.2, e]; ring
  · rw [hv' (Or.inr (not_le.1 h3)), mul_zero]

section RingAlg

variable {b : ℤ} {F G : Fam k 4 ℂ}

theorem RingF.neg (h : RingF b F) : RingF b (fun C => -F C) :=
  (h.slow_mul (d := 0) (e := b) (G := fun _ => const (-1)) (isO_numeral _) (fun _ => Slow.const _)
    (by linarith)).congr' fun C => by rw [map_neg, map_one, neg_one_mul]
theorem RingF.sub (h : RingF b F) (h' : RingF b G) : RingF b (fun C => F C - G C) :=
  (h.add h'.neg).congr' fun _ => (sub_eq_add_neg _ _).symm

end RingAlg

section Main

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ} {b e : ℤ} {j ℓ : ℕ} {s ζ υ s₁ : Fam k 4 ℂ}

/-- The identity which is behind Lemma 8.3: on the region of the second stage, the main part of the
linear terms is given by the equation on the line. -/
theorem lin_main (h : LineOut j ℓ b e s ζ υ s₁) (hs : ∀ C, SupT 5 (s C)) :
    ∀ᶠ C in ev k, ∀ q : Pt 4, q 0 ∈ J2 C →
      (pd 0 (per C.P (ζ C)) + const (((j : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) * per C.P (ζ C) +
        const ((C.Γ : ℝ) : ℂ) * (const (C.ik ℓ) * (UP C * per C.P (ζ C)) -
          const (C.ik ℓ) * (WP C * per C.P (lift 3 (chcC C.L) * υ C))) -
        const ((C.Γ : ℝ) : ℂ) * per C.P (s C) : Prof) q =
      (const ((C.Γ : ℝ) : ℂ) * per C.P (s₁ C) : Prof) q := by
  filter_upwards [h.eq, h.van, ev_const_le_L (k := k) 8] with C h1 h2 hL q hq
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases q
  have hq' : t ∈ J2 C := hq
  have p1 := perOK5 C (h.supT C)
  have p2 := perOK5 C (hs C)
  have p3 := perOK5 C (h.supT₁ C)
  have p4 := perOK_L C ((supT_chcC C.L).mul_right (υ C))
  set θ' := redT C.P θ with hθ'
  have h3 := h1 t x y θ' hq'
  have hΓ : ((C.Γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast C.Γ_pos.ne'
  have e0 : pd 0 (per C.P (ζ C)) ![t, x, y, θ] = pd 0 (ζ C) ![t, x, y, θ'] := by
    rw [pd_per p1, per_vec (p1.pd 0)]
  have e1 : per C.P (ζ C) ![t, x, y, θ] = ζ C ![t, x, y, θ'] := per_vec p1 _ _ _ _
  have e2 : per C.P (s C) ![t, x, y, θ] = s C ![t, x, y, θ'] := per_vec p2 _ _ _ _
  have e3 : per C.P (s₁ C) ![t, x, y, θ] = s₁ C ![t, x, y, θ'] := per_vec p3 _ _ _ _
  have e4 : per C.P (lift 3 (chcC C.L) * υ C) ![t, x, y, θ] = ((chic C.L θ' : ℝ) : ℂ) * υ C ![t, x, y, θ'] :=
    per_vec p4 _ _ _ _
  have e5 : UP C ![t, x, y, θ] = ((U0 θ' * cut 4 5 θ' : ℝ) : ℂ) := per_vec (perOK5 C supT_uloc) _ _ _ _
  have e6 : WP C ![t, x, y, θ] = ((d1 W0 θ' : ℝ) : ℂ) := per_vec (perOK5 C supT_wloc) _ _ _ _
  have e7 : ((U0 θ' * cut 4 5 θ' : ℝ) : ℂ) * ζ C ![t, x, y, θ'] = ((U0 θ' : ℝ) : ℂ) * ζ C ![t, x, y, θ'] := by
    by_cases h4 : |θ'| ≤ 4
    · rw [cut_eq_one (by norm_num) (by norm_num) h4, mul_one]
    · rw [vanK_all hL (h.supT C) (h.supZ C) h2 hq' (Or.inr (by linarith [not_le.1 h4])), mul_zero, mul_zero]
  have e8 : ((d1 W0 θ' : ℝ) : ℂ) * ((chic C.L θ' : ℝ) : ℂ) = ((d1 W0 θ' : ℝ) : ℂ) := by
    by_cases h4 : |θ'| ≤ 3
    · rw [chic_one (by linarith)]; simp
    · rw [d1_W0_zero (Or.inr (not_le.1 h4).le)]; simp
  change pd 0 (per C.P (ζ C)) _ + (((j : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) * per C.P (ζ C) _ +
    ((C.Γ : ℝ) : ℂ) * (C.ik ℓ * (UP C _ * per C.P (ζ C) _) -
      C.ik ℓ * (WP C _ * per C.P (lift 3 (chcC C.L) * υ C) _)) - ((C.Γ : ℝ) : ℂ) * per C.P (s C) _ =
    ((C.Γ : ℝ) : ℂ) * per C.P (s₁ C) _
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  push_cast at h3 ⊢
  have hg : ((C.Γ : ℝ) : ℂ) * ((C.Γ : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hΓ
  linear_combination ((C.Γ : ℝ) : ℂ) * h3 - pd 0 (ζ C) ![t, x, y, θ'] * hg -
    ((C.Γ : ℝ) : ℂ) * C.ik ℓ * υ C ![t, x, y, θ'] * e8

end Main

end MHD
