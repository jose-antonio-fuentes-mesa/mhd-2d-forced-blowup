/-
Section 9.3 of the paper: the correction `v` of the stream function, and the size of the layer.
-/
import Mhd.Final.Moll2

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace MHD

open SF Fm

variable {k : ℕ}

/-- The times of the layer. -/
def J0 : Config k → Set ℝ := fun C => Ico (C.τ 0) C.tf

/-- The region `t ∈ J`, for all `x`; all the derivatives cost `Λ^c`. -/
def frX (J : Config k → Set ℝ) (c : ℕ) : Frame k 3 where
  R C := {p | p 0 ∈ J C}
  cost C _ := C.Λ ^ c
  cost_pos C _ := pow_pos C.Λ_pos c

section FSops

variable {J : Config k → Set ℝ} {a b a' b' : ℤ} {F G : Fam k 3 ℂ} {c : ℕ}

/-- The union of the three intervals of time. -/
theorem isO_J0 {δ : Weight k 3} (h1 : IsO (fr3 Ja c) F δ) (h2 : IsO (fr3 Jb c) F δ) (h3 : IsO (fr3 J2 c) F δ) :
    IsO (fr3 J0 c) F δ := by
  have h12 : IsO (fr3 (fun C => Ja C ∪ Jb C) c) F δ := IsO.union h1 h2 (Eventually.of_forall fun C p hp => by
    rcases hp.1 with h | h
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr ⟨h, hp.2⟩) (fun _ => rfl) fun _ => rfl
  refine IsO.union h12 h3 (Eventually.of_forall fun C p hp => ?_) (fun _ => rfl) fun _ => rfl
  by_cases t1 : p 0 < C.τ 1 - C.Λ⁻¹
  · exact Or.inl ⟨Or.inl ⟨hp.1.1, t1⟩, hp.2⟩
  · rw [not_lt] at t1
    by_cases t2 : p 0 < C.tB + (C.pw 182)⁻¹
    · exact Or.inl ⟨Or.inr ⟨C.on_lt.trans_le t1, t2⟩, hp.2⟩
    · rw [not_lt] at t2
      exact Or.inr ⟨⟨by have := inv_pos.2 (C.pw_pos 182); linarith, hp.1.2⟩, hp.2⟩

theorem FS.up (h : FS J a b F) (ha : a ≤ a') (hb : b ≤ b') : FS J a' b' F := by
  obtain ⟨Ff, Fs, h1, h2, h3⟩ := h
  exact ⟨Ff, Fs, h1.up ha, h2.up hb, h3⟩

theorem FS.of_fast (h : IsO (fr3 J (qq k)) F (Wt a one1)) : FS J a b F :=
  ⟨F, fun _ => 0, h, isO_zero3, Eventually.of_forall fun _ _ _ => Eventually.of_forall fun q => by
    rw [coe_add, Pi.add_apply]; exact (add_zero _).symm⟩

theorem FS.of_slow (h : IsO (fr3 J 185) F (Wt b one1)) : FS J a b F :=
  ⟨fun _ => 0, F, isO_zero3, h, Eventually.of_forall fun _ _ _ => Eventually.of_forall fun q => by
    rw [coe_add, Pi.add_apply]; exact (zero_add _).symm⟩

theorem FS.add (h : FS J a b F) (h' : FS J a b G) : FS J a b (fun C => F C + G C) := by
  obtain ⟨Ff, Fs, h1, h2, h3⟩ := h
  obtain ⟨Gf, Gs, k1, k2, k3⟩ := h'
  refine ⟨_, _, h1.add k1, h2.add k2, ?_⟩
  filter_upwards [h3, k3] with C e1 e2 p hp
  filter_upwards [e1 p hp, e2 p hp] with q q1 q2
  rw [coe_add, Pi.add_apply, q1, q2]
  change Ff C q + Fs C q + (Gf C q + Gs C q) = Ff C q + Gf C q + (Fs C q + Gs C q)
  ring

/-- Multiplication by a function whose derivatives cost `Λ^{185}`. -/
theorem FS.mul {d : ℤ} (hG : IsO (fr3 J 185) G (Wt d one1)) (h : FS J a b F) :
    FS J (d + a) (d + b) (fun C => G C * F C) := by
  obtain ⟨Ff, Fs, h1, h2, h3⟩ := h
  refine ⟨_, _, (hG.mono3 le_qq).coef_mul h1 le_rfl, hG.coef_mul h2 le_rfl, ?_⟩
  filter_upwards [h3] with C e1 p hp
  filter_upwards [e1 p hp] with q q1
  rw [coe_mul, Pi.mul_apply, q1]
  change G C q * (Ff C q + Fs C q) = G C q * Ff C q + G C q * Fs C q
  ring

theorem FS.congr (h : FS J a b F) (e : ∀ᶠ C in ev k, ∀ p ∈ (fr3 J 185).R C, ⇑(F C) =ᶠ[𝓝 p] ⇑(G C)) : FS J a b G := by
  obtain ⟨Ff, Fs, h1, h2, h3⟩ := h
  refine ⟨Ff, Fs, h1, h2, ?_⟩
  filter_upwards [h3, e] with C a b p hp
  exact (b p hp).symm.trans (a p hp)

/-- The class with derivatives that cost `λ`. -/
theorem FS.isO (h : FS J a b F) {d : ℤ} (ha : a ≤ d) (hb : b ≤ d) : IsO (fr3 J (qq k)) F (Wt d one1) := by
  obtain ⟨Ff, Fs, h1, h2, h3⟩ := h
  refine ((h1.up ha).add ((h2.up hb).mono3 le_qq)).congr ?_
  filter_upwards [h3] with C e p hp using (e p hp).symm

end FSops

namespace LayerData

variable (D : LayerData k)

/-! ### The size of `Φ` and `𝐀` -/

theorem Jb_J1 : ∀ᶠ C : Config k in ev k, Jb C ⊆ J1 C := Eventually.of_forall Jb_sub

theorem fs_Phi_a : FS Ja 0 210 (fun C => C.sh (D.Phi C)) := by
  have hb := bq_le k
  have hq := qq_ge k
  have hR : (0 : ℤ) ≤ R₁ k := Nat.cast_nonneg _
  have p1 := isO_etb4.coef_mul (D.isO_Bo1.toJa) (d := 0) (by linarith)
  refine FS.of_fast ((p1.sh ev_Ja (by omega)).congr (Eventually.of_forall fun C p hp => ?_))
  exact (ev_sh (D.near_a (C := C) (p := fun i => C.gsh i p) hp.1.2).1).symm

theorem fs_Phi_b : FS Jb 0 210 (fun C => C.sh (D.Phi C)) := by
  have hq := qq_ge k
  have hx := D.h1.inX
  have h1 := (hx.clZ.NS (s := 0) ev_J1_sub timeW_ww.thInd).wt_mono wle_ww_one
  have h2 := ((hx.clM.Sl (s := 1) ev_J1_sub timeW_ww fun C => (hx.supZ C).nav).wt_mono wle_ww_one).of_eq
    (b := 210) (by norm_num)
  have F1 := (h1.mono_J (s' := 1) Jb_J1 le_rfl).sh ev_Jb (by omega)
  have F2 := (h2.mono_J (s' := 1) Jb_J1 le_rfl).sh_slow ev_Jb (c := 185) (by norm_num) (by norm_num)
    fun C => Config.slow_Sl _
  refine ((FS.of_fast (b := 210) F1).add (FS.of_slow (a := 0) F2)).congr (Eventually.of_forall fun C p hp => ?_)
  refine EventuallyEq.symm ((ev_sh (D.near_b (C := C) (p := fun i => C.gsh i p) hp.1.1 hp.1.2).1).trans
    (Eventually.of_forall fun q => ?_))
  rw [Config.Bo, map_add]

theorem fs_Phi_2 : FS J2 0 210 (fun C => C.sh (D.Phi C)) := by
  have F2 := D.slow_PsF.sh_Ev
  have F1 := isO_sh_Ev (I := insert 0 D.I) (X := fun C => C.BF (D.Zt C) - C.PsF (D.Zt C)) (a := 0)
    (fun C i hi => by
      have h1 := Config.Sup_BF (C := C) (D.wx_t.supZ C) i hi
      have h2 : (C.PsF (D.Zt C)).co i = 0 := ((D.wx_t.supZ C).cmap _) i hi
      rw [Fm.co_sub, h1, h2, sub_zero]) fun i => by
        by_cases hi : i.2 = 0
        · refine ((D.wx_t.clZ i).NS (s := 149) ev_J2_sub thInd_one).congr' fun C => ?_
          rw [Fm.co_sub, Config.co_BF, co_PsF, ite_eq_left hi, hi, Config.Bl, ite_eq_left rfl, Config.Bo]; ring
        · refine (((D.wx_t.wZ i hi).wd).Bl_wd hi).wd_one.congr' fun C => ?_
          rw [Fm.co_sub, Config.co_BF, co_PsF, ite_eq_right hi, sub_zero]
  refine ((FS.of_fast (b := 210) F1).add (FS.of_slow (a := 0) F2)).congr (Eventually.of_forall fun C p hp => ?_)
  refine EventuallyEq.symm ((ev_sh (D.near_2 (C := C) (p := fun i => C.gsh i p) hp.1.1).1).trans
    (Eventually.of_forall fun q => ?_))
  rw [← map_add, ← map_add, sub_add_cancel]

theorem fs_AA_a : FS Ja 0 ((qq k : ℤ) - 200) (fun C => C.sh (D.AA C)) := by
  have hb := bq_le k
  have hq := qq_ge k
  have hR : (0 : ℤ) ≤ R₁ k := Nat.cast_nonneg _
  have p1 := isO_etb4.coef_mul (D.h1.inX.clA.toJa) (d := 0) (by linarith)
  refine FS.of_fast ((p1.sh ev_Ja (by omega)).congr (Eventually.of_forall fun C p hp => ?_))
  exact (ev_sh (D.near_a (C := C) (p := fun i => C.gsh i p) hp.1.2).2.1).symm

theorem fs_AA_b : FS Jb 0 ((qq k : ℤ) - 200) (fun C => C.sh (D.AA C)) := by
  have hq := qq_ge k
  have hx := D.h1.inX
  have F1 := ((hx.clA.wt_mono wle_ww_one).mono_J (s' := 1) Jb_J1 le_rfl).sh ev_Jb (by omega)
  have F2 := ((isO_Aext (k := k)).mono_J (s' := 1) Jb_J1 le_rfl).sh_slow ev_Jb (c := 185) (by norm_num) (by norm_num)
    fun C => C.slow_Aext _
  refine ((FS.of_fast F1).add (FS.of_slow (a := 0) F2)).congr (Eventually.of_forall fun C p hp => ?_)
  refine EventuallyEq.symm ((ev_sh (D.near_b (C := C) (p := fun i => C.gsh i p) hp.1.1 hp.1.2).2.1).trans
    (Eventually.of_forall fun q => ?_))
  rw [map_add]

theorem fs_AA_2 : FS J2 0 ((qq k : ℤ) - 200) (fun C => C.sh (D.AA C)) := by
  have F1 := isO_sh_Ev (X := fun C => D.At C) D.wx_t.supA fun i => D.wx_t.clA i
  refine FS.of_fast (F1.congr (Eventually.of_forall fun C p hp => ?_))
  exact (ev_sh (D.near_2 (C := C) (p := fun i => C.gsh i p) hp.1.1).2.1).symm

/-! ### The fast error -/

theorem isO_shEr : IsO (fr3 J0 (qq k)) (fun C => C.sh (D.Er C)) (Wt (-(JJ k : ℤ) - 1) one1) := by
  have hq := qq_ge k
  have hx := D.h1.inX
  have hb := bq_le k
  have hR : (0 : ℤ) ≤ R₁ k := Nat.cast_nonneg _
  have e0 := hx.clZ.Ef (s := 0) ev_J1_sub timeW_ww.thInd
  refine isO_J0 ?_ ?_ ?_
  · have p1 := isO_etb4.coef_mul (e0.toJa) (d := -(JJ k : ℤ) - 1) (by linarith)
    refine (p1.sh ev_Ja (by omega)).congr (Eventually.of_forall fun C p hp => ?_)
    exact (ev_sh (D.near_a (C := C) (p := fun i => C.gsh i p) hp.1.2).2.2).symm
  · have p1 := ((e0.wt_mono wle_ww_one).of_eq (b := -(JJ k : ℤ) - 1) (by ring)).mono_J (s' := 1) Jb_J1 le_rfl
    refine (p1.sh ev_Jb (by omega)).congr (Eventually.of_forall fun C p hp => ?_)
    exact (ev_sh (D.near_b (C := C) (p := fun i => C.gsh i p) hp.1.1 hp.1.2).2.2).symm
  · have p1 := isO_sh_Ev (I := insert 0 D.I) (X := fun C : Config k => C.ElF (D.Zt C))
      (fun C => (D.wx_t.supZ C).cmap _) fun i => (D.wx_t.isO_El i).of_eq (b := -(JJ k : ℤ) - 1) (by ring)
    refine p1.congr (Eventually.of_forall fun C p hp => ?_)
    exact (ev_sh (D.near_2 (C := C) (p := fun i => C.gsh i p) hp.1.1).2.2).symm

end LayerData

end MHD
