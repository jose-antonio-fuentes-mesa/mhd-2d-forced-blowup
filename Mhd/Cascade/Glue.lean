/-
Lemma 2.1 of the paper, continued: the equations at a fixed time, and the solution on `[0, T)` obtained
from a sequence of stream functions `φ_n, ψ_n` which do not change any more, as `n` grows, for the
times `t < b_n`, where `b_n ↑ T`.
-/
import Mhd.Cascade.Stream

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace MHD

open SF

/-- The pressure of Lemma 2.1. -/
def press (φ ψ ϕ : SF3 ℝ) : SF3 ℝ := -potential (resid₁ φ ψ ϕ) (resid₂ φ ψ ϕ)

theorem curl_resid_at {φ ψ ϕ : SF3 ℝ} {t : ℝ}
    (h : ∀ x y : ℝ, lap ϕ ![t, x, y] = FF φ ψ ![t, x, y]) (x y : ℝ) :
    SF.pd 1 (resid₂ φ ψ ϕ) ![t, x, y] = SF.pd 2 (resid₁ φ ψ ϕ) ![t, x, y] := by
  have h1 := congrArg (fun F : SF3 ℝ => F ![t, x, y]) (curl_resid φ ψ ϕ)
  simp only [coe_sub, Pi.sub_apply] at h1
  rw [h, sub_self] at h1
  linarith

theorem periodic2_press {φ ψ ϕ : SF3 ℝ} {t : ℝ} (h1 : IsPer φ) (h2 : IsPer ψ) (h3 : IsPer ϕ)
    (h : ∀ x y : ℝ, lap ϕ ![t, x, y] = FF φ ψ ![t, x, y]) : Periodic2 (scal (press φ ψ ϕ) t) := by
  have := periodic2_potential (isPer_resid₁ h1 h2 h3) (isPer_resid₂ h1 h2 h3) (curl_resid_at h)
    (cellInt_resid₁ h1 h2 h3 t) (cellInt_resid₂ h1 h2 h3 t)
  intro x y
  have h4 := this x y
  simp only [scal, press, coe_neg, Pi.neg_apply] at h4 ⊢
  exact ⟨by rw [h4.1], by rw [h4.2]⟩

/-- The momentum equation at time `t`. -/
theorem momentum_at {φ ψ ϕ : SF3 ℝ} {t : ℝ}
    (h : ∀ x y : ℝ, lap ϕ ![t, x, y] = FF φ ψ ![t, x, y]) (x : ℝ × ℝ) :
    vec (SF.pd 0 (-SF.pd 2 φ)) (SF.pd 0 (SF.pd 1 φ)) t x + adv (perp φ t) (perp φ t) x +
        grad (scal (press φ ψ ϕ) t) x = adv (perp ψ t) (perp ψ t) x + perp ϕ t x := by
  have h1 := pd1_potential (curl_resid_at h) x.1 x.2
  have h2 : SF.pd 2 (potential (resid₁ φ ψ ϕ) (resid₂ φ ψ ϕ)) ![t, x.1, x.2] =
      resid₂ φ ψ ϕ ![t, x.1, x.2] := by rw [pd2_potential]
  simp only [perp, adv_vec, grad_scal, press, map_neg, coe_neg, Pi.neg_apply, h1, h2, vec]
  simp only [resid₁, resid₂, map_neg, coe_add, coe_sub, coe_neg, coe_mul, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.mul_apply, Prod.mk_add_mk]
  ext <;> simp only [] <;> ring

/-- The induction equation at time `t`. -/
theorem induction_at (φ ψ : SF3 ℝ) (t : ℝ) (x : ℝ × ℝ) :
    vec (SF.pd 0 (-SF.pd 2 ψ)) (SF.pd 0 (SF.pd 1 ψ)) t x + adv (perp φ t) (perp ψ t) x =
      adv (perp ψ t) (perp φ t) x + perp (GG φ ψ) t x := by
  have e1 : SF.pd 0 (-SF.pd 2 ψ) + (-SF.pd 2 φ * SF.pd 1 (-SF.pd 2 ψ) +
      SF.pd 1 φ * SF.pd 2 (-SF.pd 2 ψ)) = (-SF.pd 2 ψ * SF.pd 1 (-SF.pd 2 φ) +
      SF.pd 1 ψ * SF.pd 2 (-SF.pd 2 φ)) + -SF.pd 2 (GG φ ψ) := by
    simp only [GG, br, map_add, map_sub, map_neg, pd_mul]
    simp only [pd_comm 2 0, pd_comm 2 1]
    ring
  have e2 : SF.pd 0 (SF.pd 1 ψ) + (-SF.pd 2 φ * SF.pd 1 (SF.pd 1 ψ) +
      SF.pd 1 φ * SF.pd 2 (SF.pd 1 ψ)) = (-SF.pd 2 ψ * SF.pd 1 (SF.pd 1 φ) +
      SF.pd 1 ψ * SF.pd 2 (SF.pd 1 φ)) + SF.pd 1 (GG φ ψ) := by
    simp only [GG, br, map_add, map_sub, pd_mul]
    simp only [pd_comm 1 0, pd_comm 2 1]
    ring
  have h1 := congrArg (fun F : SF3 ℝ => F ![t, x.1, x.2]) e1
  have h2 := congrArg (fun F : SF3 ℝ => F ![t, x.1, x.2]) e2
  simp only [perp, adv_vec, vec, Prod.mk_add_mk]
  exact Prod.ext h1 h2

/-! ### Equality of functions during an interval of time -/

/-- Two functions that agree for the times `t < b` have the same derivatives there. -/
theorem pd_eq_of_eq_lt {a a' : SF3 ℝ} {b : ℝ} (h : ∀ p : Pt 3, p 0 < b → a p = a' p) (i : Fin 3) :
    ∀ p : Pt 3, p 0 < b → SF.pd i a p = SF.pd i a' p := by
  intro p hp
  have ho : IsOpen {q : Pt 3 | q 0 < b} := isOpen_lt (continuous_apply 0) continuous_const
  exact (D_congr_of_eventuallyEq
    (by filter_upwards [ho.mem_nhds hp] with q hq using h q hq) _).eq_of_nhds

/-- Equality of all the functions built from `φ, ψ` by derivatives and products, for `t < b`. -/
def EqLt (b : ℝ) (a a' : SF3 ℝ) : Prop := ∀ p : Pt 3, p 0 < b → a p = a' p

theorem EqLt.refl (b : ℝ) (a : SF3 ℝ) : EqLt b a a := fun _ _ => rfl

theorem EqLt.symm {b : ℝ} {a a' : SF3 ℝ} (h : EqLt b a a') : EqLt b a' a := fun p hp => (h p hp).symm

theorem EqLt.pd {b : ℝ} {a a' : SF3 ℝ} (h : EqLt b a a') (i : Fin 3) :
    EqLt b (SF.pd i a) (SF.pd i a') := pd_eq_of_eq_lt h i

theorem EqLt.add {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') :
    EqLt b (a + c) (a' + c') := fun p hp => by simp [h p hp, h' p hp]

theorem EqLt.sub {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') :
    EqLt b (a - c) (a' - c') := fun p hp => by simp [h p hp, h' p hp]

theorem EqLt.mul {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') :
    EqLt b (a * c) (a' * c') := fun p hp => by simp [h p hp, h' p hp]

theorem EqLt.neg {b : ℝ} {a a' : SF3 ℝ} (h : EqLt b a a') : EqLt b (-a) (-a') :=
  fun p hp => by simp [h p hp]

theorem EqLt.lap {b : ℝ} {a a' : SF3 ℝ} (h : EqLt b a a') : EqLt b (lap a) (lap a') :=
  ((h.pd 1).pd 1).add ((h.pd 2).pd 2)

theorem EqLt.br {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') :
    EqLt b (br a c) (br a' c') := ((h.pd 1).mul (h'.pd 2)).sub ((h.pd 2).mul (h'.pd 1))

theorem EqLt.FF {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') :
    EqLt b (FF a c) (FF a' c') := ((h.lap.pd 0).add (h.br h.lap)).sub (h'.br h'.lap)

theorem EqLt.GG {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') :
    EqLt b (GG a c) (GG a' c') := (h'.pd 0).add (h.br h')

theorem EqLt.resid₁ {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') (ϕ : SF3 ℝ) :
    EqLt b (resid₁ a c ϕ) (resid₁ a' c' ϕ) :=
  ((((h.pd 2).neg.pd 0).add (((h.pd 2).neg.mul ((h.pd 2).neg.pd 1)).add
    ((h.pd 1).mul ((h.pd 2).neg.pd 2)))).sub (((h'.pd 2).neg.mul ((h'.pd 2).neg.pd 1)).add
    ((h'.pd 1).mul ((h'.pd 2).neg.pd 2)))).sub (EqLt.refl _ _)

theorem EqLt.resid₂ {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') (ϕ : SF3 ℝ) :
    EqLt b (resid₂ a c ϕ) (resid₂ a' c' ϕ) :=
  ((((h.pd 1).pd 0).add (((h.pd 2).neg.mul ((h.pd 1).pd 1)).add
    ((h.pd 1).mul ((h.pd 1).pd 2)))).sub (((h'.pd 2).neg.mul ((h'.pd 1).pd 1)).add
    ((h'.pd 1).mul ((h'.pd 1).pd 2)))).sub (EqLt.refl _ _)

theorem EqLt.press {b : ℝ} {a a' c c' : SF3 ℝ} (h : EqLt b a a') (h' : EqLt b c c') (ϕ : SF3 ℝ) :
    EqLt b (press a c ϕ) (press a' c' ϕ) := by
  intro p hp
  have e : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
  rw [MHD.press, MHD.press, coe_neg, coe_neg, Pi.neg_apply, Pi.neg_apply, e, potential_apply,
    potential_apply]
  congr 2
  · exact intervalIntegral.integral_congr fun s _ => h.resid₁ h' ϕ _ (by simpa using hp)
  · exact intervalIntegral.integral_congr fun s _ => h.resid₂ h' ϕ _ (by simpa using hp)

theorem EqLt.perp {b : ℝ} {a a' : SF3 ℝ} (h : EqLt b a a') {t : ℝ} (ht : t < b) :
    perp a t = perp a' t := by
  funext x
  exact Prod.ext ((h.pd 2).neg _ (by simpa using ht)) (h.pd 1 _ (by simpa using ht))

theorem EqLt.scal {b : ℝ} {a a' : SF3 ℝ} (h : EqLt b a a') {t : ℝ} (ht : t < b) :
    scal a t = scal a' t := by
  funext x
  exact h _ (by simpa using ht)

/-! ### Gluing -/

theorem smoothOn_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {u : ℝ → ℝ × ℝ → E}
    (h : ∀ t ∈ Ico 0 T, ∃ (a : ℝ → ℝ × ℝ → E) (τ : ℝ), t < τ ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => a q.1 q.2) ∧ ∀ s < τ, u s = a s)
    (hp : ∀ t ∈ Ico 0 T, Periodic2 (u t)) : SmoothOn ∞ (Ico 0 T) u := by
  refine ⟨fun q hq => ?_, hp⟩
  obtain ⟨a, τ, h1, h2, h3⟩ := h q.1 hq.1
  refine (h2.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  have ho : IsOpen {q : ℝ × (ℝ × ℝ) | q.1 < τ} := isOpen_lt continuous_fst continuous_const
  filter_upwards [ho.mem_nhds h1] with q' hq'
  rw [h3 _ hq']

/-- **The solution defined by a sequence of stream functions.** -/
theorem exists_glued_solution {T : ℝ} {b : ℕ → ℝ} {φ ψ : ℕ → SF3 ℝ} {ϕ G : SF3 ℝ}
    (hb : ∀ n, b n ≤ T) (hT : ∀ t < T, ∃ n, t < b n)
    (hφ : ∀ m n, EqLt (min (b m) (b n)) (φ m) (φ n)) (hψ : ∀ m n, EqLt (min (b m) (b n)) (ψ m) (ψ n))
    (hφp : ∀ n, IsPer (φ n)) (hψp : ∀ n, IsPer (ψ n)) (hϕp : IsPer ϕ)
    (hF : ∀ n, ∀ t, 0 ≤ t → t < b n → ∀ x y : ℝ, lap ϕ ![t, x, y] = FF (φ n) (ψ n) ![t, x, y])
    (hG : ∀ n, ∀ t, 0 ≤ t → t < b n → ∀ x y : ℝ, SF.pd 1 G ![t, x, y] = SF.pd 1 (GG (φ n) (ψ n)) ![t, x, y]
      ∧ SF.pd 2 G ![t, x, y] = SF.pd 2 (GG (φ n) (ψ n)) ![t, x, y]) :
    ∃ (u B : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ → ℝ × ℝ → ℝ),
      (∀ n, ∀ t < b n, u t = perp (φ n) t ∧ B t = perp (ψ n) t) ∧
      IsSolution T (perp ϕ) (perp G) u B p ∧
      SmoothOn ∞ (Ico 0 T) u ∧ SmoothOn ∞ (Ico 0 T) B ∧ SmoothOn ∞ (Ico 0 T) p := by
  classical
  choose! N hN using hT
  set u : ℝ → ℝ × ℝ → ℝ × ℝ := fun t => if t < T then perp (φ (N t)) t else 0 with hu
  set B : ℝ → ℝ × ℝ → ℝ × ℝ := fun t => if t < T then perp (ψ (N t)) t else 0 with hB
  set p : ℝ → ℝ × ℝ → ℝ := fun t => if t < T then scal (press (φ (N t)) (ψ (N t)) ϕ) t else 0 with hp
  have hu' : ∀ n, ∀ t < b n, u t = perp (φ n) t := by
    intro n t ht
    have htT := ht.trans_le (hb n)
    simp only [hu, ite_eq_left htT]
    exact (hφ (N t) n).perp (lt_min (hN t htT) ht)
  have hB' : ∀ n, ∀ t < b n, B t = perp (ψ n) t := by
    intro n t ht
    have htT := ht.trans_le (hb n)
    simp only [hB, ite_eq_left htT]
    exact (hψ (N t) n).perp (lt_min (hN t htT) ht)
  have hp' : ∀ n, ∀ t < b n, p t = scal (press (φ n) (ψ n) ϕ) t := by
    intro n t ht
    have htT := ht.trans_le (hb n)
    simp only [hp, ite_eq_left htT]
    exact ((hφ (N t) n).press (hψ (N t) n) ϕ).scal (lt_min (hN t htT) ht)
  have su : SmoothOn ∞ (Ico 0 T) u := by
    refine smoothOn_of_local (fun t ht => ⟨perp (φ (N t)), b (N t), hN t ht.2, contDiff_vec _ _,
      fun s hs => hu' _ s hs⟩) fun t ht => ?_
    rw [hu' _ t (hN t ht.2)]; exact periodic2_perp (hφp _) t
  have sB : SmoothOn ∞ (Ico 0 T) B := by
    refine smoothOn_of_local (fun t ht => ⟨perp (ψ (N t)), b (N t), hN t ht.2, contDiff_vec _ _,
      fun s hs => hB' _ s hs⟩) fun t ht => ?_
    rw [hB' _ t (hN t ht.2)]; exact periodic2_perp (hψp _) t
  have sp : SmoothOn ∞ (Ico 0 T) p := by
    refine smoothOn_of_local (fun t ht => ⟨scal (press (φ (N t)) (ψ (N t)) ϕ), b (N t), hN t ht.2,
      contDiff_scal _, fun s hs => hp' _ s hs⟩) fun t ht => ?_
    rw [hp' _ t (hN t ht.2)]
    exact periodic2_press (hφp _) (hψp _) hϕp (hF _ t ht.1 (hN t ht.2))
  have one_le : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hder : ∀ (a : ℝ → ℝ × ℝ → ℝ × ℝ) (χ : ℕ → SF3 ℝ), (∀ n, ∀ t < b n, a t = perp (χ n) t) →
      ∀ t ∈ Ico 0 T, ∀ x, derivWithin (fun s => a s x) (Ico 0 T) t =
        vec (SF.pd 0 (-SF.pd 2 (χ (N t)))) (SF.pd 0 (SF.pd 1 (χ (N t)))) t x := by
    intro a χ ha t ht x
    have h1 := (hasDerivAt_vec (-SF.pd 2 (χ (N t))) (SF.pd 1 (χ (N t))) t x).hasDerivWithinAt
      (s := Ico 0 T)
    have h2 : (fun s => a s x) =ᶠ[𝓝[Ico 0 T] t]
        fun s => vec (-SF.pd 2 (χ (N t))) (SF.pd 1 (χ (N t))) s x := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [Iio_mem_nhds (hN t ht.2)] with s hs
      rw [ha _ s hs]; rfl
    exact (h1.congr_of_eventuallyEq h2 (by rw [ha _ t (hN t ht.2)]; rfl)).derivWithin
      (uniqueDiffOn_Ico 0 T t ht)
  refine ⟨u, B, p, fun n t ht => ⟨hu' n t ht, hB' n t ht⟩, ?_, su, sB, sp⟩
  constructor
  · exact ⟨su.1.of_le one_le, su.2⟩
  · exact ⟨sB.1.of_le one_le, sB.2⟩
  · intro t ht
    refine ⟨?_, sp.2 t ht⟩
    rw [hp' _ t (hN t ht.2)]
    exact (((contDiff_scal _).comp (contDiff_const.prodMk contDiff_id)).of_le one_le :
      ContDiff ℝ 1 fun x : ℝ × ℝ => scal (press (φ (N t)) (ψ (N t)) ϕ) t x)
  · intro t ht x
    rw [hu' _ t (hN t ht.2)]; exact divg_perp _ _ _
  · intro t ht x
    rw [hB' _ t (hN t ht.2)]; exact divg_perp _ _ _
  · intro t ht x
    rw [hder u φ hu' t ht x, hu' _ t (hN t ht.2), hB' _ t (hN t ht.2), hp' _ t (hN t ht.2)]
    exact momentum_at (hF _ t ht.1 (hN t ht.2)) x
  · intro t ht x
    rw [hder B ψ hB' t ht x, hu' _ t (hN t ht.2), hB' _ t (hN t ht.2), induction_at]
    congr 1
    obtain ⟨g1, g2⟩ := hG _ t ht.1 (hN t ht.2) x.1 x.2
    exact Prod.ext (by simp [perp, vec, g2]) (by simp [perp, vec, g1])

end MHD
