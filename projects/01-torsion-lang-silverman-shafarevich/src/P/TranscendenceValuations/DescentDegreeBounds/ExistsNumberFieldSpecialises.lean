import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.DescentDegreeBounds.ApplyNonnegLam
import P.TranscendenceValuations.DescentDegreeBounds.BoundedDegreeSumAlgEquiv

set_option autoImplicit false
namespace SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination EffectiveElimination.C.SumAlgEquivSumAssocTheory Arithmetic.V.EffectiveForm NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem sumIffAeval {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := boxInProof (addBound_16 h) e le_rfl
theorem exceptionalInProof_6 {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : Exceptional g t) (l : g ≤ g') : Exceptional g' t :=
  h.imp fun _ u => ⟨u.1, boundedDegree_14 l u.2.1, u.2.2⟩
theorem famInProof_27 {g' : ℕ} (h : B.FamImpl g y w) (l : g ≤ g') : B.FamImpl g' y w := ⟨h.1, h.2.1.trans l, fun i => exceptionalInProof_6 (h.2.2 i) l⟩
theorem lamGt_7 (al : CharZeroFamCondition) (h : B.FamImpl g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : Bounded g n)
    (b : Bounded g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    MvPolynomialTotalDegreeCondition_5 ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := natDegreeNeEval w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 p3Impl primrecGtPair
theorem boundedDegreeGt {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, Bounded g (n l)) (b : ∀ l, Bounded g (m l)) (s : card σ ≤ g) :
    Bounded (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (addBound_2 o (fun μ => X (c μ)) n m) :=
  boundedDegree_23 (boundedDegree_19 (a o) (boundedDegree_14 (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (boundedDegreeCard_2 fun μ =>
    boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegree_14 (Nat.mul_le_mul_right _ s) (boundedDegreeCard_2 fun l => boundedDegree_19 (boundedDegree_14 (Nat.mul_le_mul_right _ (μ l).is_le) (boundedDegree_20 (a l) _))
      (boundedDegree_14 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (boundedDegree_20 (b l) _))).2)).1)) (boundedDegree_19 (b o) (boundedDegree_14
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (boundedDegreeCard_2 fun l => boundedDegree_20 (b l) d).2))

theorem existsNumberFieldSpecialises (al : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (sp : SubringCharZeroCondition_3) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.FamImpl g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (c3Impl : ∀ c, card (Z c) ≤ g) (b1Impl : ∀ a, Bounded g (F a))
    (b2Impl : ∀ c l, Bounded g (n c l) ∧ Bounded g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), MatrixSymCondition (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, Specialises w x → ¬Exceptional (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.subInProof_2 (xBound_2 k g)
  choose Q q1Impl q2Impl using fun c => subringInProof_18 ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (c3Impl c)).trans
    (cMFieldProperties 1 0 ((a0 0 0).add (a0 0 0))), fun l => lamGt_7 al h g1 lam (b2Impl c l).1 (b2Impl c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.subInProof_2 (sumIffAeval le_rfl)
  generalize T 30 (T 8 g) = d at q1Impl d1
  choose t ht using fun c => aevalIdentity_97 (q1Impl c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.ackBound).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, Bounded g P → Bounded g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => boundedDegreeRename_4 b _, fun _ _ x mu P => aevalIdentity_137 x mu _ _ P⟩
  obtain ⟨K, mvPolynomialInProof, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, Bounded (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * valuationLtIsAlgebraic (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      cMFieldProperties 7 39 (((a0 _ _).add ((Le.add Le.ackBound ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.ackBound)
    refine ⟨fun c => addBound_2 (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => boundedDegree_14 s
      (boundedDegreeGt (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (b2Impl c l).1) (fun l => hr.1 _ (b2Impl c l).2) (c3Impl c)),
      fun Ω _ x mu c z => ?_⟩
    have := addBoundIffMul (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, evalIdentity_42] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, s3Impl, s4Impl, cardGt⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (famInProof_27 h (xBound_2 _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (c3Impl c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (cMFieldProperties 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [boundedDegree_14 (xBound_2 _ _) (hr.1 _ (b1Impl none)), boundedDegree_14 (xBound_2 _ _) (hr.1 _ (b1Impl (some a))), mvPolynomialInProof c]) (by
      rintro (_ | a | c) <;> simp only [optionEquivLeftEqAeval, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := q2Impl c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [optionEquivLeftEqAeval, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := sumIffAeval le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := sumIffAeval le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, s3Impl, s4Impl.trans l', fun i => cardGt _⟩,
    by positivity, cMFieldProperties 1 107 ((Le.subInProof_2 (cMFieldProperties 3 39 d2)).mul (Le.subInProof_2 (s4Impl.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (exceptionalInProof_6 ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => cardLeLog p (fun μ => (cardGt _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (c3Impl c)),
    fun p b => maxLeFinitePlace p (fun μ => (cardGt _).1) b this _⟩

end
end SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
