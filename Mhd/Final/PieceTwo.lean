/-
Lemma 9.1 of the paper: the forces of the layer during the second stage.
-/
import Mhd.Final.EvClass

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- `F` is, on the region `t ∈ J`, the sum of a fast part `O(Λ^a)`, whose derivatives cost `λ`, and of a slow
part `O(Λ^b)`, whose derivatives cost `Λ^{185}`. -/
def FS (J : Config k → Set ℝ) (a b : ℤ) (F : Fam k 3 ℂ) : Prop :=
  ∃ Ff Fs : Fam k 3 ℂ, IsO (fr3 J (qq k)) Ff (Wt a one1) ∧ IsO (fr3 J 185) Fs (Wt b one1) ∧
    ∀ᶠ C in ev k, ∀ p ∈ (fr3 J 185).R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(Ff C + Fs C)

theorem isO_zero3 {J : Config k → Set ℝ} {c : ℕ} {a : ℤ} : IsO (fr3 J c) (fun _ => (0 : SF3 ℂ)) (Wt a one1) :=
  isO_zero_wt (Eventually.of_forall fun _ _ _ => zero_le_one)

/-- Local equalities are preserved by the pull-back. -/
theorem ev_sh {C : Config k} {F G : Prof} {p : Pt 3} (h : ⇑F =ᶠ[𝓝 (fun i => C.gsh i p)] ⇑G) :
    ⇑(C.sh F) =ᶠ[𝓝 p] ⇑(C.sh G) := by
  have hc : Continuous fun q : Pt 3 => (fun i => C.gsh i q : Pt 4) := continuous_pi fun i => (C.gsh i).continuous
  exact (hc.tendsto p).eventually h

/-- The numbers (3.1). -/
theorem ints (k : ℕ) : 2000 ≤ (qq k : ℤ) ∧ (R₁ k : ℤ) = qq k * (k + 1) ∧ (JJ k : ℤ) = qq k * (k + 6) ∧
    (R₂ k : ℤ) = qq k * (k + 5) ∧ (JJ k : ℤ) = R₁ k + 5 * qq k ∧ (0 : ℤ) ≤ R₁ k := by
  have h := qq_ge k
  have h1 : (R₁ k : ℤ) = qq k * (k + 1) := by rw [R₁_eq]; push_cast; ring
  have h2 : (JJ k : ℤ) = qq k * (k + 6) := by rw [JJ_eq]; push_cast; ring
  have h3 : (R₂ k : ℤ) = qq k * (k + 5) := by rw [R₂_eq]; push_cast; ring
  exact ⟨by exact_mod_cast h, h1, h2, h3, by rw [h1, h2]; ring, Nat.cast_nonneg _⟩

theorem rcΓ_io (C : Config k) (X : Fm) (i : ℕ × ℤ) :
    (io (const ((C.Γ : ℝ) : ℂ)) * X).co i = const ((C.Γ : ℝ) : ℂ) * X.co i := co_io_mul _ _ _

/-- The bracket of two families. -/
theorem isO_co_BrF {I I' : Finset (ℕ × ℤ)} {X Y : Config k → Fm} {a b : ℤ} (hX : ∀ C, Fm.Sup I (X C))
    (hY : ∀ C, Fm.Sup I' (Y C)) (h : ∀ i c, IsO F2 (fun C => C.dl i.2 c ((X C).co i)) (Wt a one1))
    (h' : ∀ i c, IsO F2 (fun C => C.dl i.2 c ((Y C).co i)) (Wt b one1)) (m : ℕ × ℤ) :
    IsO F2 (fun C => (C.BrF (X C) (Y C)).co m) (Wt (a + b) one1) := by
  have key : ∀ c c', IsO F2 (fun C : Config k => (C.Dd c (X C) * C.Dd c' (Y C)).co m) (Wt (a + b) one1) := fun c c' =>
    isO_co_mul (X := fun C : Config k => C.Dd c (X C)) (Y := fun C : Config k => C.Dd c' (Y C)) (f := fun _ => a)
      (f' := fun _ => b) (fun C => C.Sup_Dd (hX C) c) (fun C => C.Sup_Dd (hY C) c') (fun i => h i c)
      (fun i => h' i c') fun _ _ _ _ _ => le_rfl
  exact ((key 0 1).sub (key 1 0)).congr' fun C => by rw [Config.BrF_eq, Fm.co_sub]

/-! ### The slow error and the slow stream function -/

theorem isO_Es {Z : Fam k 4 ℂ} {J : Config k → Set ℝ} {s : ℕ} {a : ℤ} (hJ : ∀ᶠ C in ev k, J C ⊆ C.Ia)
    (hz : ∀ C, SupZ 1 (Z C)) (h : IsO (fr4 J s) (fun C => C.nav (Z C)) (Wt a one1)) :
    IsO (fr4 J s) (fun C => C.Es (Z C)) (Wt (a + 2 - 2 * qq k) one1) := by
  have h1 := h.Sl hJ timeW_one fun C => (hz C).nav
  have g := fun a b : Fin 2 => (isO_gm (k := k) (s := s) hJ a b).ofReal (𝕜 := ℂ)
  have n1 : (1 : Fin 4) ≠ 0 := by decide
  have n2 : (2 : Fin 4) ≠ 0 := by decide
  have h2 : IsO (fr4 J s) (fun C => C.slap (C.Sl (C.nav (Z C)))) (Wt a one1) := by
    have e2 : (const (2 : ℂ) : Prof) = 2 := map_ofNat const 2
    refine ((((g 0 0).coef_mul ((h1.pdz n1).pdz n1) (by linarith)).add
      (((isO_numeral (2 : ℂ)).coef_mul (g 0 1) (d := 0) (by norm_num)).coef_mul ((h1.pdz n2).pdz n1)
        (by linarith))).add ((g 1 1).coef_mul ((h1.pdz n2).pdz n2) (by linarith))).congr' fun C => ?_
    rw [e2]; rfl
  have h3 := (h2.sub h).νinv_mul (d := a + 1 - qq k) le_rfl
  have h4 := h3.νinv_mul (d := a + 2 - 2 * qq k) (by linarith)
  refine h4.congr' fun C => ?_
  have hν := Config.ν_mul_inv4 (C := C)
  rw [Config.Es, Config.nav]
  linear_combination C.av (Z C) * (-(const ((C.ν : ℝ) : ℂ) * const ((C.ν⁻¹ : ℝ) : ℂ) + 1)) * hν

theorem Sl_zero (C : Config k) : C.Sl (0 : Prof) = 0 := by
  have h := Config.Sl_add (C := C) (SupZ.zero (𝕜 := ℂ) (R := 1)) SupZ.zero
  rw [add_zero] at h; exact left_eq_add.1 h

theorem nav_zero (C : Config k) : C.nav 0 = 0 := by rw [Config.nav, Config.av_zero, mul_zero]

/-- The slow part of the stream functions. -/
def Config.PsF (C : Config k) (Z : Fm) : Fm :=
  Fm.cmap (fun i F => if i.2 = 0 then C.Sl (C.nav F) else 0) (fun i => by
    rw [nav_zero, Sl_zero, ite_self]) Z

theorem co_PsF (C : Config k) (Z : Fm) (i : ℕ × ℤ) :
    (C.PsF Z).co i = if i.2 = 0 then C.Sl (C.nav (Z.co i)) else 0 := rfl

namespace LayerData

variable (D : LayerData k)

theorem slow_EsF : SlowF (insert 0 D.I) (212 - 2 * qq k) (fun C => C.EsF (D.Zt C)) where
  sup C := (D.wx_t.supZ C).cmap _
  wave C i hi := by rw [Config.co_EsF, Config.Esl, ite_eq_right hi]
  slow C i := by
    rw [Config.co_EsF, Config.Esl]
    split_ifs
    · exact Config.slow_Es (D.wx_t.perZ C i)
    · exact slow_zero
  cl i := by
    by_cases hi : i.2 = 0
    · refine ((isO_Es ev_J2_sub (fun C => D.wx_t.zZ C i) (D.wx_t.clM i hi)).of_eq (by ring)).congr' fun C => ?_
      rw [Config.co_EsF, Config.Esl, ite_eq_left hi]
    · refine (isO_zero_wt one1_nonneg).congr' fun C => ?_
      rw [Config.co_EsF, Config.Esl, ite_eq_right hi]

theorem slow_PsF : SlowF (insert 0 D.I) 210 (fun C => C.PsF (D.Zt C)) where
  sup C := (D.wx_t.supZ C).cmap _
  wave C i hi := by rw [co_PsF, ite_eq_right hi]
  slow C i := by
    rw [co_PsF]
    split_ifs
    · exact Config.slow_Sl _
    · exact slow_zero
  cl i := by
    by_cases hi : i.2 = 0
    · refine (((D.wx_t.clM i hi).Sl (s := 150) ev_J2_sub timeW_one fun C => (D.wx_t.zZ C i).nav).of_eq
        (by ring)).congr' fun C => ?_
      rw [co_PsF, ite_eq_left hi]
    · exact (isO_zero_wt one1_nonneg).congr' fun C => by rw [co_PsF, ite_eq_right hi]

/-- Only the slow part of the stream function matters in the bracket with the slow error. -/
theorem brF_EsF (C : Config k) :
    C.BrF (C.BF (D.Zt C)) (C.EsF (D.Zt C)) = C.BrF (C.PsF (D.Zt C)) (C.EsF (D.Zt C)) := by
  have s1 := Config.Sup_BF (C := C) (D.wx_t.supZ C)
  have s2 : Fm.Sup (insert 0 D.I) (C.EsF (D.Zt C)) := (D.wx_t.supZ C).cmap _
  have s3 : Fm.Sup (insert 0 D.I) (C.PsF (D.Zt C)) := (D.wx_t.supZ C).cmap _
  refine ext_co fun m => ?_
  rw [Config.co_BrF' s1 s2, Config.co_BrF' s3 s2]
  refine Finset.sum_congr rfl fun p _ => ?_
  -- the difference is supported in `|z| ≤ 1`
  have hz : SupZ 1 ((C.BF (D.Zt C)).co p.1 - (C.PsF (D.Zt C)).co p.1) := by
    rw [Config.co_BF, co_PsF]
    by_cases hi : p.1.2 = 0
    · have e : C.Bl p.1.2 ((D.Zt C).co p.1) - C.Sl (C.nav ((D.Zt C).co p.1)) = C.NS ((D.Zt C).co p.1) := by
        rw [hi, Config.Bl, ite_eq_left rfl, Config.Bo]; ring
      rw [ite_eq_left hi, e]; exact (D.wx_t.zZ C p.1).NS
    · rw [ite_eq_right hi, sub_zero]
      exact (((D.wx_t.wZ p.1 hi).supZ C).Bl hi).mono (by norm_num)
  have hv : VanIn 2 ((C.EsF (D.Zt C)).co p.2) := by
    rw [Config.co_EsF, Config.Esl]
    split_ifs with h
    · exact fun q h1 h2 => Config.Es_eq_zero (D.wx_t.perZ C p.2) (D.wx_t.zZ C p.2) h1 h2
    · exact fun q _ _ => EventuallyEq.rfl
  have hd : ∀ ℓ c F G, C.dl ℓ c (F - G) = C.dl ℓ c F - C.dl ℓ c G := fun ℓ c F G => by
    simp only [Config.dl_eq, map_sub]; ring
  have e0 := (hz.dl (C := C) p.1.2 0).mul_van (hv.dl (C := C) p.2.2 1) (by norm_num)
  have e1 := (hz.dl (C := C) p.1.2 1).mul_van (hv.dl (C := C) p.2.2 0) (by norm_num)
  rw [hd] at e0 e1
  rw [Config.brl, Config.brl]
  linear_combination e0 - e1

/-- The components of the residuals. -/
theorem isO_res (i : ℕ × ℤ) :
    IsO F2 (fun C => (RwA C (D.A C) (D.Z C) (D.Aw C) (D.Zw C)).co i) (Wt (-(R₁ k : ℤ)) one1) ∧
      IsO F2 (fun C => (RwZ C (D.A C) (D.Z C) (D.Aw C) (D.Zw C)).co i) (Wt (-(R₁ k : ℤ)) one1) := by
  have h := D.h2.res
  have hE : exY (-64 - ((R₁ k + 144 : ℕ) : ℤ)) i ≤ -(R₁ k : ℤ) := by
    have := eb_mem i.1
    rw [exY]; push_cast; linarith
  by_cases hi : i.2 = 0
  · exact ⟨(h.clA i hi).up hE, (h.clZ i hi).up hE⟩
  · exact ⟨h.wA i hi _, (h.wZ i hi).isO.up hE⟩

theorem sgp_zero {C : Config k} {p : Pt 4} (h : C.tB < p 0) : ⇑(Config.sgp C.sigma) =ᶠ[𝓝 p] ⇑(0 : Prof) := by
  have ho : IsOpen {q : Pt 4 | C.tB < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  filter_upwards [ho.mem_nhds h] with q hq
  change ((C.sigma (q 0) : ℝ) : ℂ) = 0
  rw [(Config.sig_last hq).1]; simp

/-- The residuals of the base flow after the collision. -/
theorem isO_res0 :
    IsO F2 (fun C => C.tr (D.A C) + const ((C.Γ : ℝ) : ℂ) * C.brk (C.Bo (D.Z C)) (D.A C)) (Wt (-(R₁ k : ℤ)) one1) ∧
      IsO F2 (fun C => C.tr (D.Z C) + const ((C.Γ : ℝ) : ℂ) * (C.brk (C.Bo (D.Z C)) (D.Z C) -
        C.brk (D.A C) (C.lp (D.A C)))) (Wt (-(R₁ k : ℤ)) one1) := by
  constructor
  · refine ((D.h1.res.clA.wpwToJ2).up (by linarith)).congr (Eventually.of_forall fun C p hp => ?_)
    filter_upwards [sgp_zero (C := C) hp.1.1] with q hq
    rw [Config.RA, coe_sub, Pi.sub_apply, coe_mul (Config.sgp _), Pi.mul_apply, hq]
    change _ - (0 : ℂ) * _ = _
    rw [zero_mul, sub_zero]
  · refine ((D.h1.res.clZ.wpwToJ2).up (by linarith)).congr (Eventually.of_forall fun C p hp => ?_)
    filter_upwards [sgp_zero (C := C) hp.1.1] with q hq
    rw [Config.RZ, coe_sub, Pi.sub_apply, coe_mul (Config.sgp _), Pi.mul_apply, hq]
    change _ - (0 : ℂ) * _ = _
    rw [zero_mul, sub_zero]

theorem isO_co_io {F : Fam k 4 ℂ} {a : ℤ} (h : IsO F2 F (Wt a one1)) (i : ℕ × ℤ) :
    IsO F2 (fun C => (io (F C)).co i) (Wt a one1) := by
  by_cases hi : i = 0
  · refine h.congr' fun C => ?_
    rw [hi, co_io_zero]
  · exact (isO_zero_wt one1_nonneg).congr' fun C => (co_io_ne hi _).symm

/-- **Lemma 9.1 during the second stage**: the potential. -/
theorem fs_G2 : FS J2 (-(R₁ k : ℤ)) ((qq k : ℤ) - 199) (fun C => C.sh (C.GGp (D.Phi C) (D.AA C))) := by
  have t1 := isO_sh_Ev (I := insert 0 D.I ∪ D.I) (X := fun C => io (C.tr (D.A C) + const ((C.Γ : ℝ) : ℂ) *
    C.brk (C.Bo (D.Z C)) (D.A C)) + RwA C (D.A C) (D.Z C) (D.Aw C) (D.Zw C)) (fun C => by
      refine Fm.Sup.add ((sup_io _).mono fun i hi => ?_) ((D.h2.res.supA C).mono Finset.subset_union_right)
      rw [Finset.mem_singleton.1 hi]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    fun i => ((isO_co_io D.isO_res0.1 i).add (D.isO_res i).1)
  have t2 := isO_sh_wD_EvD (X := fun C => D.At C) D.wx_t.supA (fun i => D.wx_t.clA i) (-(R₁ k : ℤ))
  refine ⟨_, fun _ => 0, t1.add t2, isO_zero3, Eventually.of_forall fun C p hp => ?_⟩
  obtain ⟨h1, h2, -⟩ := D.near_2 (C := C) (p := fun i => C.gsh i p) hp.1.1
  have h3 := ev_sh (Config.ev_GGp (C := C) h1 h2)
  rw [D.GGp_2, map_add] at h3
  refine h3.trans (Eventually.of_forall fun q => ?_)
  rw [coe_add, Pi.add_apply]; exact (add_zero _).symm

/-- **Lemma 9.1 during the second stage**: the vorticity. -/
theorem fs_F2 : FS J2 (-(R₁ k : ℤ)) (-(qq k : ℤ)) (fun C => C.sh (C.FFp (D.Phi C) (D.AA C))) := by
  obtain ⟨q1, -, -, -, q5, q6⟩ := ints k
  have t1 := isO_sh_Ev (I := insert 0 D.I ∪ D.I) (X := fun C => io (C.tr (D.Z C) + const ((C.Γ : ℝ) : ℂ) *
    (C.brk (C.Bo (D.Z C)) (D.Z C) - C.brk (D.A C) (C.lp (D.A C)))) + RwZ C (D.A C) (D.Z C) (D.Aw C) (D.Zw C))
    (fun C => by
      refine Fm.Sup.add ((sup_io _).mono fun i hi => ?_) ((D.h2.res.supZ C).mono Finset.subset_union_right)
      rw [Finset.mem_singleton.1 hi]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    fun i => ((isO_co_io D.isO_res0.2 i).add (D.isO_res i).2)
  have t2 := isO_sh_wD_EvD (X := fun C => D.Zt C) D.wx_t.supZ (fun i => D.wx_t.clZ i) (-(R₁ k : ℤ))
  -- the fast errors
  have sE : ∀ C : Config k, Fm.Sup (insert 0 D.I) (C.ElF (D.Zt C)) := fun C => (D.wx_t.supZ C).cmap _
  have cE : ∀ i, IsO F2 (fun C : Config k => (C.ElF (D.Zt C)).co i) (Wt (0 - JJ k - 1) one1) := fun i => D.wx_t.isO_El i
  have sT : ∀ C : Config k, Fm.Sup (insert 0 D.I ∪ sumI (insert 0 D.I) (insert 0 D.I))
      (C.Tr (C.ElF (D.Zt C)) + io (const ((C.Γ : ℝ) : ℂ)) * C.BrF (C.BF (D.Zt C)) (C.ElF (D.Zt C))) := fun C => by
    refine Fm.Sup.add ((sE C).der.mono Finset.subset_union_left) fun i hi => ?_
    rw [rcΓ_io, Config.co_BrF' (Config.Sup_BF (D.wx_t.supZ C)) (sE C),
      Finset.filter_eq_empty_iff.2 fun p hp hpm => hi (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨p, hp, hpm⟩)), Finset.sum_empty, mul_zero]
  have t3 := isO_sh_Ev (X := fun C => C.Tr (C.ElF (D.Zt C)) + io (const ((C.Γ : ℝ) : ℂ)) *
    C.BrF (C.BF (D.Zt C)) (C.ElF (D.Zt C))) (a := -(R₁ k : ℤ)) sT fun i => by
      have u1 := ((cE i).trl i).up (b := -(R₁ k : ℤ)) (by linarith)
      have u2 := isO_co_BrF (X := fun C : Config k => C.BF (D.Zt C)) (Y := fun C : Config k => C.ElF (D.Zt C))
        (fun C => Config.Sup_BF (D.wx_t.supZ C)) sE (fun i c => D.wx_t.dlB i c) (fun i c => (cE i).dl i.2 c) i
      exact (u1.add (isO_Γc.coef_mul u2 (d := -(R₁ k : ℤ)) (by linarith))).congr' fun C => by
        rw [Fm.co_add, rcΓ_io]; rfl
  have t4 := isO_sh_wD_EvD (X := fun C : Config k => C.ElF (D.Zt C)) sE cE (-(R₁ k : ℤ))
  -- the slow errors
  have s1 := (D.slow_EsF.tr).up (b := -(qq k : ℤ)) (by linarith)
  have s2 := (D.slow_PsF.brk D.slow_EsF).const_mul (c := fun C => ((C.Γ : ℝ) : ℂ)) (e := -(qq k : ℤ)) isO_Γc (by linarith)
  have t5 := (s1.add s2).sh_Ev
  have t6 := D.slow_EsF.sh_wD (-(qq k : ℤ))
  refine ⟨_, _, ((t1.add t2).add t3).add t4, t5.add t6, Eventually.of_forall fun C p hp => ?_⟩
  obtain ⟨h1, h2, -⟩ := D.near_2 (C := C) (p := fun i => C.gsh i p) hp.1.1
  have h3 := ev_sh (Config.ev_FFp (C := C) h1 h2)
  rw [D.FFp_2, brF_EsF] at h3
  refine h3.trans (Eventually.of_forall fun q => congrArg (fun F : SF3 ℂ => F q) ?_)
  simp only [map_add, map_mul]
  ring

end LayerData

end MHD
