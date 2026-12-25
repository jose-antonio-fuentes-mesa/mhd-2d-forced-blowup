/-
Lemma 8.3 of the paper: the linear part of the equations for the components with `ℓ ≠ 0`.
-/
import Mhd.Stage2.LinDefs

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

section Main

variable {n : ℕ} {A0 A Z : Fam k 4 ℂ} {b e : ℤ} {j ℓ : ℕ} {s ζ υ s₁ : Fam k 4 ℂ}

/-- **Lemma 8.3**, together with the equation on the line. -/
theorem linmodel (hS : Stage1 n A0 A Z) (h : LineOut j ℓ b e s ζ υ s₁) (hs : ∀ C, SupT 5 (s C)) (hℓ : 1 ≤ ℓ)
    {d : ℤ} (h1 : b + 182 ≤ d) (h2 : e + 51 ≤ d) :
    RingF d (fun C : Config k => C.LZl (Z C) (j, (ℓ : ℤ)) (per C.P (ζ C)) - const ((C.Γ : ℝ) : ℂ) * per C.P (s C)) := by
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by omega
  have pζ := fun C : Config k => perOK5 C (h.supT C)
  -- the function and its stream function
  have xO : IsO F2 (fun C => per C.P (ζ C)) (Wt e wd) := h.cl.per_wd h.supT
  have xP : ∀ C : Config k, PerT C.P (per C.P (ζ C)) := fun C => perT_per (pζ C)
  have xZ : ∀ C : Config k, SupZ (1 / 4) (per C.P (ζ C)) := fun C => (h.supZ C).per _
  have xK : ∀ᶠ C in ev k, VanK C (per C.P (ζ C)) := by filter_upwards [h.van] with C hC using hC.per (pζ C)
  have bO := xO.Bl_wd hℓ0
  have bP : ∀ C : Config k, PerT C.P (C.Bl ℓ (per C.P (ζ C))) := fun C => (xP C).Bl _
  have bZ : ∀ C : Config k, SupZ (1 / 4) (C.Bl ℓ (per C.P (ζ C))) := fun C => (xZ C).Bl hℓ0
  have fP : ∀ C : Config k, PerT C.P (C.Bo (Z C)) := fun C => (hS.inX.perZ C).Bo
  have kP : ∀ C : Config k, PerT C.P (kB1 C) := fun C =>
    ((slow_cutz _ _).rc.perT).mul (perT_per (perOK5 C supT_k4))
  have kP2 : ∀ C : Config k, PerT C.P (kB2 C) := fun C => by
    have h1 : PerT C.P (1 : Prof) := by rw [← map_one const]; exact (Slow.const _).perT
    exact ((slow_cutz _ _).rc.perT).mul (h1.sub (perT_farc C))
  have cP : ∀ (C : Config k) (z : ℂ), PerT C.P (const z : Prof) := fun C z => (Slow.const _).perT
  have ikO := isO_ik (k := k) (𝓕 := F2) ℓ
  have G := isO_Γc (k := k) (𝓕 := F2)
  have Gs : ∀ C : Config k, Slow (const ((C.Γ : ℝ) : ℂ) : Prof) := fun C => Slow.const _
  -- the terms
  have t0 : RingF d (fun C : Config k => C.tr (per C.P (ζ C)) - pd 0 (per C.P (ζ C)) +
      const (C.ik ℓ) * rc (const C.ν * C.ee 1) * per C.P (ζ C)) := by
    refine ringF_of (((xO.tr_sub (s := 149) ev_J2_sub).up (by linarith)).add
      ((ikO.coef_mul ((isO_νe1 (s := 149) ev_J2_sub).ofReal) (d := -3) (by norm_num)).coef_mul xO (by linarith)))
      (fun C => ((xP C).tr.sub ((xP C).pd 0)).add (((Slow.const _).mul C.slow_νe1).perT.mul (xP C)))
      (fun C => ((xZ C).tr.sub ((xZ C).pd 0)).add ((xZ C).mul_left _)) ?_
    filter_upwards [xK] with C hC using (hC.tr.sub (hC.pd 0)).add (hC.mul_left _)
  have t1 : RingF (e - 149) (fun C : Config k => kB1 C * (C.dd 0 (C.Bo (Z C)) - UP C) * C.dl ℓ 1 (per C.P (ζ C))) := by
    refine ringF_of ((isO_dd0_Bo hS).coef_mul (xO.dl ℓ 1) (by linarith))
      (fun C => ((kP C).mul (((fP C).dd 0).sub (perT_UP C))).mul ((xP C).dl ℓ 1))
      (fun C => ((xZ C).dl ℓ 1).mul_left _) ?_
    filter_upwards [xK] with C hC using (hC.dl ℓ 1).mul_left _
  have t2 : RingF (e - 149) (fun C : Config k => UP C * (C.dl ℓ 1 (per C.P (ζ C)) - const (C.ik ℓ) * per C.P (ζ C))) := by
    refine ringF_of (isO_UP.coef_mul (xO.dl1_sub ℓ) (by linarith))
      (fun C => (perT_UP C).mul (((xP C).dl ℓ 1).sub ((cP C _).mul (xP C))))
      (fun C => (((xZ C).dl ℓ 1).sub ((xZ C).mul_left _)).mul_left _) ?_
    filter_upwards [xK] with C hC using ((hC.dl ℓ 1).sub (hC.mul_left _)).mul_left _
  have t3 : RingF (e - 149) (fun C : Config k => C.dd 1 (C.Bo (Z C)) * C.dl ℓ 0 (per C.P (ζ C))) := by
    refine ringF_of ((isO_dd1_Bo hS.inX).coef_mul (xO.dl ℓ 0) (by linarith))
      (fun C => ((fP C).dd 1).mul ((xP C).dl ℓ 0)) (fun C => ((xZ C).dl ℓ 0).mul_left _) ?_
    filter_upwards [xK] with C hC using (hC.dl ℓ 0).mul_left _
  have t4 : RingF (e - 149) (fun C : Config k => C.dd 1 (Z C) * C.dl ℓ 0 (C.Bl ℓ (per C.P (ζ C)))) :=
    ringF_of ((isO_dd1_Zb hS.inX).coef_mul (bO.dl ℓ 0) (by linarith))
      (fun C => ((hS.inX.perZ C).dd 1).mul ((bP C).dl ℓ 0)) (fun C => ((bZ C).dl ℓ 0).mul_left _)
      (Eventually.of_forall fun C => (vanK_dd_Zb hS C 1).mul_right _)
  have t5 : RingF (e - 149) (fun C : Config k => kB2 C * (C.dd 0 (Z C) - WP C) * C.dl ℓ 1 (C.Bl ℓ (per C.P (ζ C)))) :=
    ringF_of ((isO_dd0_Zb hS).coef_mul (bO.dl ℓ 1) (by linarith))
      (fun C => ((kP2 C).mul (((hS.inX.perZ C).dd 0).sub (perT_WP C))).mul ((bP C).dl ℓ 1))
      (fun C => ((bZ C).dl ℓ 1).mul_left _)
      (Eventually.of_forall fun C => (((vanK_dd_Zb hS C 0).sub (vanK_WP C)).mul_left _).mul_right _)
  have t6 : RingF (e - 149) (fun C : Config k => WP C * (C.dl ℓ 1 (C.Bl ℓ (per C.P (ζ C))) -
      const (C.ik ℓ) * C.Bl ℓ (per C.P (ζ C)))) :=
    ringF_of (isO_WP.coef_mul (bO.dl1_sub ℓ) (by linarith))
      (fun C => (perT_WP C).mul (((bP C).dl ℓ 1).sub ((cP C _).mul (bP C))))
      (fun C => (((bZ C).dl ℓ 1).sub ((bZ C).mul_left _)).mul_left _)
      (Eventually.of_forall fun C => (vanK_WP C).mul_right _)
  have t7 : RingF (e - 149) (fun C : Config k => const (C.ik ℓ) * WP C * (C.Bl ℓ (per C.P (ζ C)) -
      C.Dp (C.al ℓ) (per C.P (ζ C)))) :=
    ringF_of ((ikO.coef_mul isO_WP (d := 0) (by norm_num)).coef_mul (xO.Bl_sub hℓ0) (by linarith))
      (fun C => ((cP C _).mul (perT_WP C)).mul ((bP C).sub (xP C).Dp))
      (fun C => ((bZ C).sub (xZ C).Dp).mul_left _)
      (Eventually.of_forall fun C => ((vanK_WP C).mul_left _).mul_right _)
  have t8 : Negl (fun C : Config k => const (C.ik ℓ) * WP C * (C.Dp (C.al ℓ) (per C.P (ζ C)) -
      per C.P (lift 3 (chcC C.L) * υ C))) :=
    h.inv.mul_left (ikO.coef_mul isO_WP (d := 0) (by norm_num))
  have t9 : Negl (fun C : Config k => farc C * C.dl ℓ 1 (C.Bl ℓ (per C.P (ζ C))) * (C.dd 0 (Z C) - WP C)) := by
    have z1 : IsO F2 (fun C => C.dd 0 (Z C)) (Wt 0 one1) :=
      ((hS.inX.clZ.wt_mono wle_ww_one).dd (s := 0) ev_J1_sub 0).toJ2
    exact (far_negl (bO.dl ℓ 1)).mul_right (z1.sub isO_WP)
  have t10 : RingF d (fun C : Config k => const ((C.Γ : ℝ) : ℂ) * per C.P (s₁ C)) := by
    refine RingF.slow_mul G Gs (b := b - 18) ?_ (by linarith)
    exact ⟨s₁, h.supT₁, h.supZ₁, h.van₁, h.cl₁, Negl.zero.congr' fun C => (sub_self _).symm⟩
  -- the sum
  have u1 := ((((t1.add t2).sub t3).add t4).sub t5).sub t6
  have u2 := (((u1.sub t7).negl t8.neg).negl t9.neg).slow_mul G Gs (e := d) (by linarith)
  have hsum := (t0.add u2).add t10
  have hm0 := lin_main h hs
  have hL0 := ev_const_le_L (k := k) 8
  refine hsum.congr ?_
  filter_upwards [hm0, h.van, hL0] with C hm hv hL p hp
  filter_upwards [(isOpen_J2 C).mem_nhds hp.1] with q hq
  have m := hm q hq
  have c1 := kB1_mul hL (h.supT C) (h.supZ C) hv (q := q) hq ℓ 1
  have h3 := czz_mul ((bZ C).dl (C := C) ℓ 1)
  have key : C.LZl (Z C) (j, (ℓ : ℤ)) (per C.P (ζ C)) - const ((C.Γ : ℝ) : ℂ) * per C.P (s C) =
      C.tr (per C.P (ζ C)) - pd 0 (per C.P (ζ C)) + const (C.ik ℓ) * rc (const C.ν * C.ee 1) * per C.P (ζ C) +
      const ((C.Γ : ℝ) : ℂ) * (kB1 C * (C.dd 0 (C.Bo (Z C)) - UP C) * C.dl ℓ 1 (per C.P (ζ C)) +
        UP C * (C.dl ℓ 1 (per C.P (ζ C)) - const (C.ik ℓ) * per C.P (ζ C)) -
        C.dd 1 (C.Bo (Z C)) * C.dl ℓ 0 (per C.P (ζ C)) + C.dd 1 (Z C) * C.dl ℓ 0 (C.Bl ℓ (per C.P (ζ C))) -
        kB2 C * (C.dd 0 (Z C) - WP C) * C.dl ℓ 1 (C.Bl ℓ (per C.P (ζ C))) -
        WP C * (C.dl ℓ 1 (C.Bl ℓ (per C.P (ζ C))) - const (C.ik ℓ) * C.Bl ℓ (per C.P (ζ C))) -
        const (C.ik ℓ) * WP C * (C.Bl ℓ (per C.P (ζ C)) - C.Dp (C.al ℓ) (per C.P (ζ C))) +
        -(const (C.ik ℓ) * WP C * (C.Dp (C.al ℓ) (per C.P (ζ C)) - per C.P (lift 3 (chcC C.L) * υ C))) +
        -(farc C * C.dl ℓ 1 (C.Bl ℓ (per C.P (ζ C))) * (C.dd 0 (Z C) - WP C))) +
      const ((C.Γ : ℝ) : ℂ) * per C.P (s₁ C) +
      ((pd 0 (per C.P (ζ C)) + const (((j : ℝ) * (C.hr * C.Γ) : ℝ) : ℂ) * per C.P (ζ C) +
        const ((C.Γ : ℝ) : ℂ) * (const (C.ik ℓ) * (UP C * per C.P (ζ C)) -
          const (C.ik ℓ) * (WP C * per C.P (lift 3 (chcC C.L) * υ C))) -
        const ((C.Γ : ℝ) : ℂ) * per C.P (s C)) - const ((C.Γ : ℝ) : ℂ) * per C.P (s₁ C)) -
      const ((C.Γ : ℝ) : ℂ) * (C.dd 0 (C.Bo (Z C)) - UP C) *
        (kB1 C * C.dl ℓ 1 (per C.P (ζ C)) - C.dl ℓ 1 (per C.P (ζ C))) := by
    rw [Config.LZl, Config.trl_eq, kB2]
    linear_combination const ((C.Γ : ℝ) : ℂ) * (C.dd 0 (Z C) - WP C) * (1 - farc C) * h3
  rw [key]
  have e : ∀ (S M T K X Y : Prof), M q = T q → X q = Y q → S q = (S + (M - T) - K * (X - Y)) q := by
    intro S M T K X Y h1 h2
    change S q = S q + (M q - T q) - K q * (X q - Y q)
    rw [h1, h2]; ring
  exact e _ _ _ _ _ _ m c1

end Main

end MHD
