/-
Lemmas 6.3 and 6.4 of the paper: the model problem in terms of `A` and the vorticity `Z`, with a
prescribed state at the time `t_B`.
-/
import Mhd.Stage1.ThetaCut

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF

variable {k : ℕ}

/-- **The class `𝒳(Λ^a)`** of Section 6.3. -/
structure InX (a : ℤ) (A Z : Fam k 4 ℂ) : Prop where
  perA : ∀ C, PerT C.P (A C)
  perZ : ∀ C, PerT C.P (Z C)
  supA : ∀ C, SupZ 1 (A C)
  supZ : ∀ C, SupZ 1 (Z C)
  clA : IsO (fr4 J1 1) A (Wt a ww)
  clZ : IsO (fr4 J1 1) Z (Wt a ww)
  clM : IsO (fr4 J1 1) (fun C => C.nav (Z C)) (Wt (a + 210) ww)

/-- **The class `𝒴(Λ^a)`** of Section 6.3. -/
structure InY (a : ℤ) (SA SZ : Fam k 4 ℂ) : Prop where
  perA : ∀ C, PerT C.P (SA C)
  perZ : ∀ C, PerT C.P (SZ C)
  supA : ∀ C, SupZ 1 (SA C)
  supZ : ∀ C, SupZ 1 (SZ C)
  clA : IsO (fr4 J1 1) SA (Wt a wpw)
  clZ : IsO (fr4 J1 1) SZ (Wt a wpw)
  clM : IsO (fr4 J1 1) (fun C => C.nav (SZ C)) (Wt (a + 210) wpw)

/-- A function with zero derivative in time which vanishes at one time is zero. -/
theorem eq_zero_of_pd0 {F : Prof} {t₀ : ℝ} (h : pd 0 F = 0) (h0 : ∀ x y θ : ℝ, F ![t₀, x, y, θ] = 0) :
    F = 0 := by
  ext p
  obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F ![s, x, y, θ]) 0 s := fun s => by
    have := hasDerivAt_e0 F x y θ s
    rwa [h] at this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t t₀
  rw [this, h0]; rfl

theorem eq_of_pd0 {F : Prof} (h : pd 0 F = 0) (t t' x y θ : ℝ) : F ![t, x, y, θ] = F ![t', x, y, θ] := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F ![s, x, y, θ]) 0 s := fun s => by
    have := hasDerivAt_e0 F x y θ s
    rwa [h] at this
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t t'

namespace Config

variable {C : Config k}

theorem Uop_zero (κ : ℝ) (b : SF ℝ ℝ) : Uop κ b 0 = 0 := by
  refine Prod.ext ?_ ?_
  · change const _ * (shT b 0 + shT (-b) 0) + const _ * (shT b 0 - shT (-b) 0) = 0
    simp
  · change const _ * (shT b 0 - shT (-b) 0) + const _ * (shT b 0 + shT (-b) 0) = 0
    simp

theorem Uinv_zero (n : ℕ) : C.Uinv n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Uinv, Uop_zero, ih]

theorem Useq_zero (n : ℕ) : C.Useq 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Useq_succ, ih, Uop_zero]

theorem prim0_zero (a : ℝ) : prim 0 a (0 : Prof) = 0 := by ext p; simp [prim_apply]

theorem solve_zero_src (X₀ : Prof × Prof) : C.solve X₀ 0 = C.Useq X₀ (2 * C.N) := by
  have e : (prim 0 (C.τ 0) (C.Uinv (2 * C.N) 0).1, prim 0 (C.τ 0) (C.Uinv (2 * C.N) 0).2) =
      (0 : Prof × Prof) := by
    rw [Uinv_zero]; exact Prod.ext (prim0_zero _) (prim0_zero _)
  rw [solve, e, add_zero]

theorem stable_T4 : Stable fun F : Prof => C.T 4 F = -F where
  add F G h h' := by rw [T_add, h, h', neg_add]
  smul c F h := by rw [T_const_mul, h, mul_neg]
  sh b F h := by
    have : C.T 4 (shT b F) = shT b (C.T 4 F) := by rw [T, T, shT_shT, shT_shT, add_comm]
    rw [this, h, map_neg]
  pr a F h := by
    have h1 : C.T 4 (prim 0 a F) = prim 0 a (C.T 4 F) := shT_prim0 _ _ _
    rw [h1, h, prim_neg]

/-- Functions which change sign under `θ ↦ θ + 4L` have zero average. -/
theorem av_of_T4 {F : Prof} (hp : PerT C.P F) (h : C.T 4 F = -F) : C.av F = 0 := by
  have h1 : C.av (C.T 4 F) = C.av F := by rw [T, av_shT]; exact (slow_av hp).shT _
  rw [h, av_neg] at h1
  have h2 : (2 : ℂ) • C.av F = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  ext p
  have h3 := congrArg (fun G : Prof => G p) h2
  change (2 : ℂ) * C.av F p = 0 at h3
  simpa using h3

theorem pd0_T (n : ℤ) (F : Prof) : pd 0 (C.T n F) = C.T n (pd 0 F) := by
  rw [T, pd0_shT, d1, D_const, map_zero, map_zero, zero_mul, add_zero]; rfl

theorem pd0_Hin {a φ : Prof} (ha : SupT C.L a) (hφ : SupT C.L φ) (h1 : pd 0 a = 0) (h2 : pd 0 φ = 0) :
    pd 0 (C.Hin a φ) = 0 := by
  have hz : PerOK C.P (0 : Prof) := PerOK_of (SupT.zero (R := C.L))
  have e0 : per C.P (0 : Prof) = 0 := by ext p; rw [per_apply hz]; rfl
  have e1 : pd 0 (per C.P a) = 0 := by rw [pd_per (PerOK_of ha), h1, e0]
  have e2 : pd 0 (per C.P φ) = 0 := by rw [pd_per (PerOK_of hφ), h2, e0]
  have e3 : ∀ n, C.T n (0 : Prof) = 0 := fun n => map_zero _
  rw [Hin, pd_mul, pd_const, mul_zero, add_zero, pd0_T, astar]
  simp only [map_add, map_sub, pd0_T, e1, e2, e3, add_zero, sub_zero, mul_zero]

theorem supZ_Hin {a φ : Prof} {R : ℝ} (ha : SupZ R a) (hφ : SupZ R φ) : SupZ R (C.Hin a φ) := by
  have h : ∀ n F, SupZ R F → SupZ R (C.T n F) := fun n F h => h.shT _
  have h1 := ha.per C.P
  have h2 := hφ.per C.P
  exact (h _ _ ((((h _ _ (h1.add h2)).sub (h _ _ (h1.sub h2))).sub (h _ _ (h1.add h2))).add
    (h _ _ (h1.sub h2)))).mul_left _

theorem perT_Hin {a φ : Prof} (ha : SupT C.L a) (hφ : SupT C.L φ) : PerT C.P (C.Hin a φ) := by
  have h : ∀ n F, PerT C.P F → PerT C.P (C.T n F) := fun n F h => h.shT _
  have h1 := perT_per (PerOK_of ha)
  have h2 := perT_per (PerOK_of hφ)
  exact (Slow.const _).perT.mul (h _ _ ((((h _ _ (h1.add h2)).sub (h _ _ (h1.sub h2))).sub
    (h _ _ (h1.add h2))).add (h _ _ (h1.sub h2))))

/-- **Lemma 6.3:** the relation between the two forms of the model problem. -/
theorem AZ_of_AH {A H SA SZ m : Prof} (h : C.Sol A H SA (C.In (C.In SZ))) (hH : PerT C.P H)
    (hSZ : PerT C.P SZ) (hav : C.av H = 0) (hm : Slow m) (hm' : pd 0 m = C.av SZ) :
    pd 0 A = rc (lift 0 C.sigM) * C.In (pd 3 (pd 3 H) + m) + SA ∧
      pd 0 (pd 3 (pd 3 H) + m) = rc (lift 0 C.sigP) * pd 3 (pd 3 (pd 3 A)) + SZ ∧
      C.av (pd 3 (pd 3 H) + m) = m ∧ C.In (pd 3 (pd 3 H) + m) = pd 3 H ∧
      C.In (C.In (pd 3 (pd 3 H) + m)) = H := by
  have e1 : C.In (pd 3 (pd 3 H) + m) = pd 3 H := by
    rw [In_add, In_slow hm, add_zero, In_pd3 (hH.pd 3), av_pd3 hH, sub_zero]
  have hs : ∀ f : SF ℝ ℝ, pd 3 (rc (lift 0 f)) = 0 := fun f => slow_time f 3 (by decide)
  refine ⟨by rw [e1]; exact h.eqA, ?_, by rw [av_add, av_pd3 (hH.pd 3), zero_add, av_slow hm], e1,
    by rw [e1, In_pd3 hH, hav, sub_zero]⟩
  have e2 : ∀ (f : SF ℝ ℝ) (F : Prof), pd 3 (rc (lift 0 f) * F) = rc (lift 0 f) * pd 3 F := fun f F => by
    rw [pd_mul, hs, mul_zero, add_zero]
  rw [map_add, hm', pd_comm 0 3, pd_comm 0 3, h.eqH, map_add, map_add, e2, e2, pd3_pd3_In_In hSZ]
  ring

end Config

/-! ### Lemma 6.4 -/

/-- The conclusions of Lemma 6.4. -/
structure IsSolver (a : ℤ) (SA SZ φ : Fam k 4 ℂ) (A Z : Fam k 4 ℂ) : Prop where
  inX : InX a A Z
  eqA : ∀ C, pd 0 (A C) = rc (lift 0 C.sigM) * C.In (Z C) + SA C
  eqZ : ∀ C, pd 0 (Z C) = rc (lift 0 C.sigP) * pd 3 (pd 3 (pd 3 (A C))) + SZ C
  tarA : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → A C ![C.tB, x, y, θ] = 0
  tarI : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → C.In (Z C) ![C.tB, x, y, θ] =
    pd 3 (φ C) ![C.tB, x, y, θ] - θ * C.av (Z C) ![C.tB, x, y, θ]
  tarZ : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 → Z C ![C.tB, x, y, θ] =
    pd 3 (pd 3 (φ C)) ![C.tB, x, y, θ]
  cells : ∀ C : Config k, SA C = 0 → SZ C = 0 → ∀ t x y θ : ℝ, C.tB ≤ t → |θ| < C.L - 1 →
    A C ![t, x, y, θ + 2 * C.L] = φ C ![t, x, y, θ] ∧ A C ![t, x, y, θ - 2 * C.L] = -φ C ![t, x, y, θ]

/-- The weight `𝗐₁`. -/
def w1 : Weight k 4 := fun C _ => C.wj 1

theorem isO_Hin {a φ : Fam k 4 ℂ} {b : ℤ} (ha : IsO (fr4 J1 1) a (Wt b one1))
    (hφ : IsO (fr4 J1 1) φ (Wt b one1)) (hat : ∀ C, SupT C.L (a C)) (hφt : ∀ C, SupT C.L (φ C)) :
    IsO (fr4 J1 1) (fun C => C.Hin (a C) (φ C)) (Wt b w1) := by
  have h1 := ha.per' (Eventually.of_forall fun C => Config.PerOK_of (hat C)) thInd_one
  have h2 := hφ.per' (Eventually.of_forall fun C => Config.PerOK_of (hφt C)) thInd_one
  have hT : ∀ (n : ℤ) {F : Fam k 4 ℂ}, IsO (fr4 J1 1) F (Wt b one1) →
      IsO (fr4 J1 1) (fun C => C.T n (F C)) (Wt b one1) := fun n F h => h.shc thInd_one
  have h3 := hT 2 ((((hT (-1) (h1.add h2)).sub (hT (-3) (h1.sub h2))).sub (hT (-5) (h1.add h2))).add
    (hT (-7) (h1.sub h2)))
  have hc : IsO (fr4 J1 1) (fun C : Config k => (const ((-(C.rr (2 * C.N - 1))⁻¹ : ℝ) : ℂ) : Prof)) w1 := by
    refine isO_const ⟨3, ?_⟩
    filter_upwards [ev_Lc (k := k)] with C hL p _
    have hw := C.wj_pos 1
    have hL2 := C.hL
    have L0 := C.L_pos
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, Config.abs_rr_inv hL C.N_pos, w1]
    calc C.kj 1 * C.wj 1 ≤ (2 * C.L ^ 2) * C.wj 1 := by gcongr; exact C.kj_le 1
      _ ≤ (C.L * C.L ^ 2) * C.wj 1 := by gcongr
      _ = _ := by ring
  refine (hc.mul h3).mono (.of_le (Eventually.of_forall fun C p _ => le_of_eq ?_))
  simp only [Wt, one1, w1]; ring

/-- Solutions with small data at `τ₀`. -/
theorem isO_solve {X0 S0A S0H : Fam k 4 ℂ} {b : ℤ} (hSA : IsO (fr4 J1 1) S0A (Wt b wpw))
    (hSH : IsO (fr4 J1 1) S0H (Wt b wpw)) (hX : IsO (fr4 J1 1) X0 (Wt b w1))
    (h0 : ∀ C, pd 0 (X0 C) = 0) :
    IsO (fr4 J1 1) (fun C => (C.solve (0, X0 C) (S0A C, S0H C)).1) (Wt b ww) ∧
      IsO (fr4 J1 1) (fun C => (C.solve (0, X0 C) (S0A C, S0H C)).2) (Wt b ww) := by
  refine Sol.isO (fun C => C.solve_sol (0, X0 C) (S0A C, S0H C) (map_zero _) (h0 C)) hSA hSH
    fun w hw => ?_
  obtain ⟨N, hN⟩ := hX w
  refine ⟨N, ?_⟩
  filter_upwards [hN] with C hC x y θ hx hy
  have L0 := C.L_pos
  have hz := Λz_pos C b
  have hw1 := C.wj_pos 1
  have e1 := pdw_eq_of_slice (F := (C.solve (0, X0 C) (S0A C, S0H C)).1) (G := 0) (t₀ := C.τ 0)
    (fun x y θ => (C.solve_init _ _ x y θ).1) hw x y θ
  have e2 := pdw_eq_of_slice (F := (C.solve (0, X0 C) (S0A C, S0H C)).2) (G := X0 C) (t₀ := C.τ 0)
    (fun x y θ => (C.solve_init _ _ x y θ).2) hw x y θ
  rw [e1, e2, pdw_zero]
  constructor
  · simp only [coe_zero, Pi.zero_apply, norm_zero]; positivity
  · have h1 := hC ![C.τ 0, x, y, θ] ⟨τ0_mem_J1 C, hx, hy⟩
    have hc : wcost ((fr4 (k := k) J1 1).cost C) w = 1 := by
      clear h1 hN hC e1 e2
      induction w with
      | nil => rfl
      | cons i w ih =>
        rw [wcost_cons, ih fun j hj => hw j (List.mem_cons_of_mem _ hj)]
        have := hw i (by simp)
        fin_cases i <;> first | exact absurd rfl this | exact one_mul _
    rw [hc, one_mul] at h1
    exact h1

/-- **Lemma 6.4**, without the symmetries. -/
theorem exists_solver {a : ℤ} {SA SZ φ : Fam k 4 ℂ} (hS : InY a SA SZ)
    (hφ : IsO (fr4 J1 1) φ (Wt a one1)) (hφ0 : ∀ C, pd 0 (φ C) = 0) (hφz : ∀ C, SupZ 1 (φ C)) :
    ∃ A Z : Fam k 4 ℂ, IsSolver a SA SZ φ A Z := by
  -- the average of the vorticity
  set m : Fam k 4 ℂ := fun C => prim 0 (C.τ 0) (C.av (SZ C)) with hm
  have hms : ∀ C, Slow (m C) := fun C => by
    rw [Slow, hm]
    change pd 3 (prim 0 _ _) = 0
    rw [pd_prim_ne (by decide), Config.slow_av (hS.perZ C), Config.prim0_zero]
  have hm0 : ∀ C, pd 0 (m C) = C.av (SZ C) := fun C => pd_prim_self _ _ _
  have hmz : ∀ C, SupZ 1 (m C) := fun C => (hS.supZ C).av.prim0 _
  have hmO : IsO (fr4 J1 1) m (Wt a ww) := (hS.clZ.av timeW_wpw.thInd).primJ1
  have hmM : IsO (fr4 J1 1) (fun C => const ((C.ν : ℝ) : ℂ) ^ 2 * m C) (Wt (a + 210) ww) := by
    refine hS.clM.primJ1.congr' fun C => ?_
    rw [Config.nav, ← map_pow, prim_const_mul]
  -- the particular solution
  set XP : ∀ C : Config k, Prof × Prof := fun C => C.solve (0, 0) (SA C, C.In (C.In (SZ C))) with hXP
  have hPO := isO_solve (X0 := fun _ => 0) hS.clA ((hS.clZ.In timeW_wpw.thInd).In timeW_wpw.thInd)
    (isO_zero_wt (Eventually.of_forall fun C _ _ => (C.wj_pos 1).le)) (fun C => map_zero _)
  have hPz : ∀ C, SupZ 1 (XP C).1 ∧ SupZ 1 (XP C).2 := fun C =>
    (Config.stable_supZ 1).solve C SupZ.zero SupZ.zero (hS.supA C) (hS.supZ C).In.In
  have hPp : ∀ C, PerT C.P (XP C).1 ∧ PerT C.P (XP C).2 := fun C =>
    (Config.stable_perT C.P).solve C PerT.zero PerT.zero (hS.perA C) (hS.perZ C).In.In
  have hPs : ∀ C : Config k, C.Sol (XP C).1 (XP C).2 (SA C) (C.In (C.In (SZ C))) := fun C =>
    C.solve_sol (0, 0) _ (map_zero _) (map_zero _)
  have hPi : ∀ C : Config k, ∀ x y θ : ℝ, (XP C).1 ![C.τ 0, x, y, θ] = 0 ∧ (XP C).2 ![C.τ 0, x, y, θ] = 0 :=
    fun C x y θ => C.solve_init (0, 0) _ x y θ
  -- its average is zero
  have hPav : ∀ C : Config k, C.av (XP C).2 = 0 := by
    intro C
    refine eq_zero_of_pd0 (t₀ := C.τ 0) ?_ fun x y θ => ?_
    · rw [Config.pd_av, (hPs C).eqH, Config.av_add, Config.av_slow_mul (Slow.rc (slow_lift _)),
        Config.av_pd3 (hPp C).1, mul_zero, zero_add, Config.av_In (hS.perZ C).In]
    · rw [Config.av, kerOp3_vec]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s _ => ?_)
      rw [(hPi C x y (θ + s)).2, mul_zero]
  -- the target of the control
  set χ : ∀ C : Config k, Prof := fun C => rc (lift 3 (chic C.L)) with hχ
  set χ2 : ∀ C : Config k, Prof := fun C => rc (lift 3 (idF * idF * chic C.L)) with hχ2
  have hχt : ∀ C, SupT C.L (χ C) := fun C t x y θ h => by
    change ((chic C.L θ : ℝ) : ℂ) = 0
    rw [chic_zero h.le]; simp
  have hχ2t : ∀ C, SupT C.L (χ2 C) := fun C t x y θ h => by
    change ((θ * θ * chic C.L θ : ℝ) : ℂ) = 0
    rw [chic_zero h.le]; simp
  have hχ0 : ∀ C, pd 0 (χ C) = 0 := fun C => by
    change pd 0 (rc _) = 0
    rw [pd_ofReal, pd_lift_ne (by decide), map_zero]
  have hχ20 : ∀ C, pd 0 (χ2 C) = 0 := fun C => by
    change pd 0 (rc _) = 0
    rw [pd_ofReal, pd_lift_ne (by decide), map_zero]
  set at' : Fam k 4 ℂ := fun C => -(χ C * frz C.tB (XP C).1) with hat
  set ph : Fam k 4 ℂ := fun C => χ C * (φ C - frz C.tB (XP C).2) -
    const (1 / 2) * (χ2 C * frz C.tB (m C)) with hph
  have hatT : ∀ C, SupT C.L (at' C) := fun C => ((hχt C).mul_right _).neg
  have hphT : ∀ C, SupT C.L (ph C) := fun C =>
    ((hχt C).mul_right _).sub (((hχ2t C).mul_right _).mul_left _)
  have hatZ : ∀ C, SupZ 1 (at' C) := fun C => (((hPz C).1.frz _).mul_left _).neg
  have hphZ : ∀ C, SupZ 1 (ph C) := fun C =>
    (((hφz C).sub ((hPz C).2.frz _)).mul_left _).sub ((((hmz C).frz _).mul_left _).mul_left _)
  have hat0 : ∀ C, pd 0 (at' C) = 0 := fun C => by
    change pd 0 (-(χ C * frz C.tB (XP C).1)) = 0
    rw [map_neg, pd_mul, hχ0, pd0_frz]; ring
  have hph0 : ∀ C, pd 0 (ph C) = 0 := fun C => by
    change pd 0 (χ C * (φ C - frz C.tB (XP C).2) - const (1 / 2) * (χ2 C * frz C.tB (m C))) = 0
    simp only [map_sub, pd_mul, pd_const, hχ0, hχ20, pd0_frz, hφ0]; ring
  -- the size of the target
  have hfr : ∀ {F : Fam k 4 ℂ}, IsO (fr4 J1 1) F (Wt a ww) →
      IsO (fr4 J1 1) (fun C => frz C.tB (F C)) (Wt a one1) := fun {F} hF =>
    hF.frz (Eventually.of_forall tB_mem_J1) ⟨0, Eventually.of_forall fun C p _ => by
      change C.wf C.tB ≤ _; rw [C.wf_tB, pow_zero, one_mul]; exact le_rfl⟩
      (Eventually.of_forall fun _ _ _ => zero_le_one)
  have hatO : IsO (fr4 J1 1) at' (Wt a one1) :=
    ((isO_chic.ofReal).coef_mul (hfr hPO.1) (by linarith)).neg
  have hphO : IsO (fr4 J1 1) ph (Wt a one1) :=
    ((isO_chic.ofReal).coef_mul (hφ.sub (hfr hPO.2)) (by linarith)).sub
      ((isO_numeral (1 / 2 : ℂ)).coef_mul ((isO_sq_chic.ofReal).coef_mul (hfr hmO) le_rfl) (by linarith))
  -- the controlled solution
  set XC : ∀ C : Config k, Prof × Prof := fun C => C.solve (0, C.Hin (at' C) (ph C)) (0, 0) with hXC
  have hin0 : ∀ C : Config k, pd 0 (C.Hin (at' C) (ph C)) = 0 := fun C =>
    Config.pd0_Hin (hatT C) (hphT C) (hat0 C) (hph0 C)
  have h0w : IsO (fr4 J1 1) (fun _ => (0 : Prof)) (Wt a (wpw (k := k))) :=
    isO_zero_wt (Eventually.of_forall fun C p _ => (mul_pos (C.pf_pos _) (C.wf_pos _)).le)
  have hCO := isO_solve h0w h0w (isO_Hin hatO hphO hatT hphT) hin0
  have hCz : ∀ C, SupZ 1 (XC C).1 ∧ SupZ 1 (XC C).2 := fun C =>
    (Config.stable_supZ 1).solve C SupZ.zero (Config.supZ_Hin (hatZ C) (hphZ C)) SupZ.zero SupZ.zero
  have hCp : ∀ C, PerT C.P (XC C).1 ∧ PerT C.P (XC C).2 := fun C =>
    (Config.stable_perT C.P).solve C PerT.zero (Config.perT_Hin (hatT C) (hphT C)) PerT.zero PerT.zero
  have hCs : ∀ C : Config k, C.Sol (XC C).1 (XC C).2 0 0 := fun C =>
    C.solve_sol (0, C.Hin (at' C) (ph C)) (0, 0) (map_zero _) (hin0 C)
  have hCav : ∀ C : Config k, C.av (XC C).2 = 0 := fun C => by
    refine Config.av_of_T4 (hCp C).2 ((Config.stable_T4 (C := C)).solve C ?_
      (Config.T_four_Hin (hatT C) (hphT C)) ?_ ?_).2
    all_goals (change C.T 4 0 = -0; rw [neg_zero]; exact map_zero _)
  have hCv : ∀ C : Config k, ∀ t x y θ : ℝ, C.tB ≤ t → |θ| < C.L → _ := fun C t x y θ ht hθ => by
    have := Config.control_values C.N_pos (hatT C) (hphT C) ht x y hθ
    rw [← Config.solve_zero_src] at this
    exact this
  -- the solution
  set A : Fam k 4 ℂ := fun C => (XP C).1 + (XC C).1 with hA
  set H : Fam k 4 ℂ := fun C => (XP C).2 + (XC C).2 with hH
  set Z : Fam k 4 ℂ := fun C => pd 3 (pd 3 (H C)) + m C with hZ
  have hsol : ∀ C : Config k, C.Sol (A C) (H C) (SA C) (C.In (C.In (SZ C))) := fun C => by
    have := (hPs C).add (hCs C)
    rwa [add_zero, add_zero] at this
  have hHp : ∀ C, PerT C.P (H C) := fun C => (hPp C).2.add (hCp C).2
  have hHav : ∀ C : Config k, C.av (H C) = 0 := fun C => by
    change C.av ((XP C).2 + (XC C).2) = 0
    rw [Config.av_add, hPav, hCav, add_zero]
  have hrel := fun C : Config k => Config.AZ_of_AH (hsol C) (hHp C) (hS.perZ C) (hHav C) (hms C) (hm0 C)
  have hAO : IsO (fr4 J1 1) A (Wt a ww) := hPO.1.add hCO.1
  have hHO : IsO (fr4 J1 1) H (Wt a ww) := hPO.2.add hCO.2
  have hZO : IsO (fr4 J1 1) Z (Wt a ww) :=
    ((hHO.pdz (i := 3) (by decide)).pdz (i := 3) (by decide)).add hmO
  -- the values at the time `t_B`
  have hloc : ∀ C : Config k, ∀ x y θ : ℝ, |θ| < C.L - 1 →
      ⇑(frz C.tB (H C)) =ᶠ[𝓝 ![C.tB, x, y, θ]]
        ⇑(frz C.tB (φ C) - const (1 / 2) * (rc (X 3) * rc (X 3)) * frz C.tB (m C) : Prof) := by
    intro C x y θ hθ
    have ho : IsOpen {p : Pt 4 | |p 3| < C.L - 1} := isOpen_lt (continuous_apply 3).abs continuous_const
    filter_upwards [ho.mem_nhds hθ] with p hp
    obtain ⟨t, x, y, θ, rfl⟩ := pt4_cases p
    change |θ| < C.L - 1 at hp
    have h1 := (hCv C C.tB x y θ le_rfl (by linarith)).1.2
    have hc : chic C.L θ = 1 := chic_one hp.le
    rw [frz_vec]
    change (XP C).2 _ + (XC C).2 _ = frz C.tB (φ C) _ - 1 / 2 * (((θ : ℝ) : ℂ) * ((θ : ℝ) : ℂ)) * frz C.tB (m C) _
    refine (congrArg _ h1).trans ?_
    change (XP C).2 _ + (((chic C.L θ : ℝ) : ℂ) * (φ C _ - frz C.tB (XP C).2 _) -
      1 / 2 * (((θ * θ * chic C.L θ : ℝ) : ℂ) * frz C.tB (m C) _)) = _
    rw [hc, frz_vec, frz_vec, frz_vec, frz_vec]
    push_cast; ring
  have h33 : (3 : Fin 4) ≠ 0 := by decide
  have hX3 : pd 3 (rc (X 3)) = 1 := by rw [pd_ofReal, pd_X_self, map_one]
  have hms' : ∀ C : Config k, pd 3 (frz C.tB (m C)) = 0 := fun C => by
    rw [pd_frz_ne _ _ h33, hms C, map_zero]
  have hhalf : (const (1 / 2) * 2 : Prof) = 1 := by
    have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [e, ← map_mul, ← map_one const]; norm_num
  have hd1 : ∀ C : Config k, pd 3 (frz C.tB (φ C) - const (1 / 2) * (rc (X 3) * rc (X 3)) * frz C.tB (m C) : Prof) =
      pd 3 (frz C.tB (φ C)) - rc (X 3) * frz C.tB (m C) := by
    intro C
    rw [map_sub, pd_mul, pd_mul, pd_mul, pd_const, hX3, hms' C]
    linear_combination (-(rc (X 3) * frz C.tB (m C))) * hhalf
  have hd2 : ∀ C : Config k, pd 3 (pd 3 (frz C.tB (φ C)) - rc (X 3) * frz C.tB (m C) : Prof) =
      pd 3 (pd 3 (frz C.tB (φ C))) - frz C.tB (m C) := by
    intro C
    rw [map_sub, pd_mul, hX3, hms' C]; ring
  refine ⟨A, Z, ⟨fun C => (hPp C).1.add (hCp C).1, fun C => (((hHp C).pd 3).pd 3).add (hms C).perT,
    fun C => (hPz C).1.add (hCz C).1, fun C => ((((hPz C).2.add (hCz C).2).pd 3).pd 3).add (hmz C),
    hAO, hZO, hmM.congr' fun C => by rw [Config.nav, (hrel C).2.2.1]⟩, fun C => (hrel C).1,
    fun C => (hrel C).2.1, ?_, ?_, ?_, ?_⟩
  · intro C x y θ hθ
    have h1 := (hCv C C.tB x y θ le_rfl (by linarith)).1.1
    have hc : chic C.L θ = 1 := chic_one hθ.le
    change (XP C).1 _ + (XC C).1 _ = 0
    refine (congrArg _ h1).trans ?_
    change (XP C).1 _ + -(((chic C.L θ : ℝ) : ℂ) * frz C.tB (XP C).1 _) = 0
    rw [hc, frz_vec]; push_cast; ring
  · intro C x y θ hθ
    rw [(hrel C).2.2.2.1, (hrel C).2.2.1]
    have h1 := (D_congr_of_eventuallyEq (hloc C x y θ hθ) (Pi.single 3 1)).eq_of_nhds
    change pd 3 _ _ = pd 3 _ _ at h1
    rw [hd1, pd_frz_ne _ _ h33, frz_vec, pd_frz_ne _ _ h33] at h1
    rw [h1]
    change frz _ (pd 3 (φ C)) _ - ((θ : ℝ) : ℂ) * frz C.tB (m C) _ = _
    rw [frz_vec, frz_vec]
  · intro C x y θ hθ
    have h1 := (D_congr_of_eventuallyEq (D_congr_of_eventuallyEq (hloc C x y θ hθ) (Pi.single 3 1))
      (Pi.single 3 1)).eq_of_nhds
    change pd 3 (pd 3 _) _ = pd 3 (pd 3 _) _ at h1
    rw [hd1, hd2, pd_frz_ne _ _ h33, pd_frz_ne _ _ h33, frz_vec, pd_frz_ne _ _ h33, pd_frz_ne _ _ h33] at h1
    change pd 3 (pd 3 (H C)) _ + m C _ = _
    rw [h1]
    change frz _ (pd 3 (pd 3 (φ C))) _ - frz C.tB (m C) _ + _ = _
    rw [frz_vec, frz_vec]; ring
  · intro C h1 h2 t x y θ ht hθ
    have hP0 : XP C = 0 := by
      change C.solve (0, 0) (SA C, C.In (C.In (SZ C))) = 0
      rw [h1, h2, Config.In_zero, Config.In_zero]
      exact (Config.solve_zero_src 0).trans (Config.Useq_zero _)
    have hm0' : m C = 0 := by
      change prim 0 (C.τ 0) (C.av (SZ C)) = 0
      rw [h2, Config.av_zero, Config.prim0_zero]
    have hph' : ph C ![t, x, y, θ] = φ C ![t, x, y, θ] := by
      change ((chic C.L θ : ℝ) : ℂ) * (φ C _ - frz C.tB (XP C).2 _) -
        1 / 2 * (χ2 C _ * frz C.tB (m C) _) = _
      have e1 : (XP C).2 = 0 := by rw [hP0]; rfl
      rw [e1, hm0', map_zero, chic_one hθ.le]
      simp
    obtain ⟨_, h3, h4⟩ := hCv C t x y θ ht (by linarith)
    have e1 : (XP C).1 = 0 := by rw [hP0]; rfl
    have e2 : ∀ p, A C p = (XC C).1 p := fun p => by
      change (XP C).1 p + (XC C).1 p = _
      rw [e1]; exact zero_add _
    rw [e2, e2]
    exact ⟨h3.trans hph', h4.trans (by rw [hph'])⟩

/-! ### Symmetries -/

theorem IsO.half_add {𝓕 : Frame k 4} {F G : Fam k 4 ℂ} {ς : Weight k 4} {a : ℤ} (hF : IsO 𝓕 F (Wt a ς))
    (hG : IsO 𝓕 G (Wt a ς)) : IsO 𝓕 (fun C => const (1 / 2) * (F C + G C)) (Wt a ς) :=
  (isO_numeral (1 / 2 : ℂ)).coef_mul (hF.add hG) (by linarith)

theorem SupZ.half_add {R : ℝ} {F G : Prof} (h : SupZ R F) (h' : SupZ R G) :
    SupZ R (const (1 / 2) * (F + G)) := (h.add h').mul_left _

theorem PerT.half_add {P : ℝ} {F G : Prof} (h : PerT P F) (h' : PerT P G) :
    PerT P (const (1 / 2) * (F + G)) := (Slow.const _).perT.mul (h.add h')

theorem nav_half_add {C : Config k} (F G : Prof) :
    C.nav (const (1 / 2) * (F + G)) = const (1 / 2) * (C.nav F + C.nav G) := by
  rw [Config.nav, Config.av_const_mul, Config.av_add, Config.nav, Config.nav]; ring

/-- The conclusions of Lemma 6.4 are convex. -/
theorem IsSolver.half_add {a : ℤ} {SA SZ φ A Z A' Z' : Fam k 4 ℂ} (h : IsSolver a SA SZ φ A Z)
    (h' : IsSolver a SA SZ φ A' Z') : IsSolver a SA SZ φ (fun C => const (1 / 2) * (A C + A' C))
      (fun C => const (1 / 2) * (Z C + Z' C)) := by
  have hhalf : (const (1 / 2) * 2 : Prof) = 1 := by
    have e : (2 : Prof) = const 2 := (map_ofNat const 2).symm
    rw [e, ← map_mul, ← map_one const]; norm_num
  have hpd : ∀ (i : Fin 4) (F G : Prof), pd i (const (1 / 2) * (F + G)) =
      const (1 / 2) * (pd i F + pd i G) := fun i F G => by
    rw [pd_mul, pd_const, mul_zero, add_zero, map_add]
  have hv : ∀ (F G : Prof) (p : Pt 4), (const (1 / 2) * (F + G) : Prof) p = 1 / 2 * (F p + G p) :=
    fun _ _ _ => rfl
  refine ⟨⟨fun C => (h.inX.perA C).half_add (h'.inX.perA C), fun C => (h.inX.perZ C).half_add (h'.inX.perZ C),
    fun C => (h.inX.supA C).half_add (h'.inX.supA C), fun C => (h.inX.supZ C).half_add (h'.inX.supZ C),
    h.inX.clA.half_add h'.inX.clA, h.inX.clZ.half_add h'.inX.clZ,
    (h.inX.clM.half_add h'.inX.clM).congr' fun C => (nav_half_add _ _).symm⟩, fun C => ?_, fun C => ?_,
    fun C x y θ hθ => ?_, fun C x y θ hθ => ?_, fun C x y θ hθ => ?_, fun C h1 h2 t x y θ ht hθ => ?_⟩
  · rw [hpd, h.eqA, h'.eqA, Config.In_const_mul, Config.In_add]
    linear_combination SA C * hhalf
  · rw [hpd, h.eqZ, h'.eqZ, hpd, hpd, hpd]
    linear_combination SZ C * hhalf
  · rw [hv, h.tarA C x y θ hθ, h'.tarA C x y θ hθ]; ring
  · rw [Config.In_const_mul, Config.In_add, Config.av_const_mul, Config.av_add, hv, hv,
      h.tarI C x y θ hθ, h'.tarI C x y θ hθ]; ring
  · rw [hv, h.tarZ C x y θ hθ, h'.tarZ C x y θ hθ]; ring
  · obtain ⟨a1, a2⟩ := h.cells C h1 h2 t x y θ ht hθ
    obtain ⟨a3, a4⟩ := h'.cells C h1 h2 t x y θ ht hθ
    rw [hv, hv, a1, a2, a3, a4]; constructor <;> ring

/-- The conjugate of a solution. -/
theorem IsSolver.conj {a : ℤ} {SA SZ φ A Z : Fam k 4 ℂ} (h : IsSolver a SA SZ φ A Z)
    (h1 : ∀ C, SF.conj (SA C) = SA C) (h2 : ∀ C, SF.conj (SZ C) = SZ C) (h3 : ∀ C, SF.conj (φ C) = φ C) :
    IsSolver a SA SZ φ (fun C => SF.conj (A C)) (fun C => SF.conj (Z C)) := by
  have hreal : ∀ (F : Prof), SF.conj F = F → ∀ p, (starRingEnd ℂ) (F p) = F p := fun F hF p =>
    congrArg (fun G : Prof => G p) hF
  refine ⟨⟨fun C => (h.inX.perA C).conj, fun C => (h.inX.perZ C).conj, fun C => (h.inX.supA C).conj,
    fun C => (h.inX.supZ C).conj, h.inX.clA.conj, h.inX.clZ.conj,
    h.inX.clM.conj.congr' fun C => (Config.nav_conj _).symm⟩, fun C => ?_, fun C => ?_,
    fun C x y θ hθ => ?_, fun C x y θ hθ => ?_, fun C x y θ hθ => ?_, fun C g1 g2 t x y θ ht hθ => ?_⟩
  · rw [pd_conj, h.eqA, map_add, map_mul, conj_ofReal, h1, Config.In_conj]
  · rw [pd_conj, h.eqZ, map_add, map_mul, conj_ofReal, h2, pd_conj, pd_conj, pd_conj]
  · rw [conj_apply, h.tarA C x y θ hθ, map_zero]
  · rw [Config.In_conj, conj_apply, h.tarI C x y θ hθ, map_sub, map_mul, Config.av_conj, conj_apply,
      Complex.conj_ofReal, hreal _ (by rw [← pd_conj, h3])]
  · rw [conj_apply, h.tarZ C x y θ hθ, hreal _ (by rw [← pd_conj, ← pd_conj, h3])]
  · obtain ⟨a1, a2⟩ := h.cells C g1 g2 t x y θ ht hθ
    rw [conj_apply, conj_apply, a1, a2, map_neg, hreal _ (h3 C)]
    exact ⟨rfl, rfl⟩

/-- The reflection of a solution. -/
theorem IsSolver.refl {a : ℤ} {SA SZ φ A Z : Fam k 4 ℂ} (h : IsSolver a SA SZ φ A Z)
    (h1 : ∀ C, rfl4 (SA C) = -SA C) (h2 : ∀ C, rfl4 (SZ C) = SZ C) (h3 : ∀ C, rfl4 (φ C) = φ C) :
    IsSolver a SA SZ φ (fun C => -rfl4 (A C)) (fun C => rfl4 (Z C)) := by
  have h33 : (3 : Fin 4) ≠ 0 := by decide
  have hev : ∀ (F : Prof), rfl4 F = F → ∀ t x y θ : ℝ, F ![t, -x, -y, -θ] = F ![t, x, y, θ] :=
    fun F hF t x y θ => by rw [← rfl4_vec, hF]
  have hd1 : ∀ C, rfl4 (pd 3 (φ C)) = -pd 3 (φ C) := fun C => by
    have := pd_rfl4_ne (φ C) h33
    rw [h3] at this
    rw [← neg_eq_iff_eq_neg]; exact this.symm
  have hd2 : ∀ C, rfl4 (pd 3 (pd 3 (φ C))) = pd 3 (pd 3 (φ C)) := fun C => by
    have := pd_rfl4_ne (pd 3 (φ C)) h33
    rw [hd1, map_neg] at this
    exact (neg_injective this).symm
  have hsl : ∀ f : SF ℝ ℝ, rfl4 (rc (lift 0 f)) = rc (lift 0 f) := fun f => rfl
  have hneg : ∀ {θ L : ℝ}, |θ| < L → |-θ| < L := fun h => by rwa [abs_neg]
  refine ⟨⟨fun C => (h.inX.perA C).rfl4.neg, fun C => (h.inX.perZ C).rfl4, fun C => (h.inX.supA C).rfl4.neg,
    fun C => (h.inX.supZ C).rfl4, (h.inX.clA.rfl4 timeW_ww.refl).neg, h.inX.clZ.rfl4 timeW_ww.refl,
    (h.inX.clM.rfl4 timeW_ww.refl).congr' fun C => (Config.nav_rfl4 (h.inX.perZ C)).symm⟩, fun C => ?_,
    fun C => ?_, fun C x y θ hθ => ?_, fun C x y θ hθ => ?_, fun C x y θ hθ => ?_,
    fun C g1 g2 t x y θ ht hθ => ?_⟩
  · rw [map_neg, pd0_rfl4, h.eqA, map_add, map_mul, hsl, h1, Config.In_rfl4 (h.inX.perZ C)]; ring
  · rw [pd0_rfl4, h.eqZ, map_add, map_mul, hsl, h2, map_neg, pd_rfl4_ne _ h33, neg_neg, pd_rfl4_ne _ h33,
      map_neg, pd_rfl4_ne _ h33, neg_neg]
  · rw [coe_neg, Pi.neg_apply, rfl4_vec, h.tarA C _ _ _ (hneg hθ), neg_zero]
  · rw [Config.In_rfl4 (h.inX.perZ C), Config.av_rfl4 (h.inX.perZ C), coe_neg, Pi.neg_apply, rfl4_vec,
      rfl4_vec, h.tarI C _ _ _ (hneg hθ), ← rfl4_vec (pd 3 (φ C)), hd1]
    change -(-(pd 3 (φ C) _) - _) = _
    push_cast; ring
  · rw [rfl4_vec, h.tarZ C _ _ _ (hneg hθ), hev _ (hd2 C)]
  · obtain ⟨a1, a2⟩ := h.cells C g1 g2 t (-x) (-y) (-θ) ht (hneg hθ)
    have e1 : -(θ + 2 * C.L) = -θ - 2 * C.L := by ring
    have e2 : -(θ - 2 * C.L) = -θ + 2 * C.L := by ring
    rw [coe_neg, Pi.neg_apply, Pi.neg_apply, rfl4_vec, rfl4_vec, e1, e2, a1, a2, hev _ (h3 C), neg_neg]
    exact ⟨rfl, rfl⟩

/-- The symmetries of a pair `(A, Z)`: real functions, `A` odd and `Z` even. -/
structure SymX (A Z : Fam k 4 ℂ) : Prop where
  conjA : ∀ C, SF.conj (A C) = A C
  conjZ : ∀ C, SF.conj (Z C) = Z C
  rflA : ∀ C, rfl4 (A C) = -A C
  rflZ : ∀ C, rfl4 (Z C) = Z C

/-- **Lemma 6.4.** -/
theorem exists_solver_sym {a : ℤ} {SA SZ φ : Fam k 4 ℂ} (hS : InY a SA SZ) (hsym : SymX SA SZ)
    (hφ : IsO (fr4 J1 1) φ (Wt a one1)) (hφ0 : ∀ C, pd 0 (φ C) = 0) (hφz : ∀ C, SupZ 1 (φ C))
    (hφc : ∀ C, SF.conj (φ C) = φ C) (hφr : ∀ C, rfl4 (φ C) = φ C) :
    ∃ A Z : Fam k 4 ℂ, IsSolver a SA SZ φ A Z ∧ SymX A Z := by
  obtain ⟨A, Z, h⟩ := exists_solver hS hφ hφ0 hφz
  have h1 := h.half_add (h.conj hsym.conjA hsym.conjZ hφc)
  have h2 := h1.half_add (h1.refl hsym.rflA hsym.rflZ hφr)
  have ec : SF.conj (const (1 / 2) : Prof) = const (1 / 2) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, conj_const, Complex.conj_ofReal]
  have er : rfl4 (const (1 / 2) : Prof) = const (1 / 2) := rfl
  refine ⟨_, _, h2, fun C => ?_, fun C => ?_, fun C => ?_, fun C => ?_⟩
  · simp only [map_mul, map_add, map_neg, ec, er, conj_conj, ← rfl4_conj]
    ring
  · simp only [map_mul, map_add, ec, er, conj_conj, ← rfl4_conj]
    ring
  · simp only [map_mul, map_add, map_neg, er, rfl4_rfl4]; ring
  · simp only [map_mul, map_add, er, rfl4_rfl4]; ring

end MHD
