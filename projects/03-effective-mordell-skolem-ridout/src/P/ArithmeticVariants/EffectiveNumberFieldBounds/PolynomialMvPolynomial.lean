module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.ArithmeticCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

namespace ArithmeticCondition_480

def polynomialMvPolynomial_97 {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem aevalIdentity_631 {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((polynomialMvPolynomial_97 p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem qEqZero_22 {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end ArithmeticCondition_480

open ArithmeticCondition_480 in
theorem arithmeticCondition_65 : ArithmeticCondition_480 := by
  intro hRankEqDim γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have hCardEqHbound : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, Bounded g (rename inlInr_66 (Y i)) := fun i => MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hY i) _
  obtain ⟨μ, R, hμ, hNormBound_3, hR, aevalElim_16⟩ := hRankEqDim (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename inlInr_66 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) hCardEqHbound hbounded
  have hAevalDistinct_8 : (polynomialMvPolynomial_97 μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply hNormBound_3
    rw [aevalIdentity_631, h0]
    simp
  have hAevalIdentity_74 : ∀ r ∈ R, (polynomialMvPolynomial_97 r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [aevalIdentity_631] at hr0
    exact qEqZero_22 _ hr0
  have aevalEqEvalEval : NatDegreeBoundedDegreeCondition (Arithmetic.PolynomialElimination.arithmeticInProof_13 M g - 1) (polynomialMvPolynomial_97 μ) :=
    MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof (MvPolynomialBoundedDegreeCondition.boundedDegreeRename hμ _)
  by_cases hS : Arithmetic.PolynomialElimination.AevalElimCondition (fun i => rename inlInr_66 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (Arithmetic.PolynomialElimination.arithmeticInProof_13 M g + 1),
        ((polynomialMvPolynomial_97 μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine hAevalDistinct_8 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (Arithmetic.PolynomialElimination.arithmeticInProof_13 M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := polynomialMvPolynomial_97 μ)).trans aevalEqEvalEval.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have hfunImpl : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [hfunImpl]
    refine (aevalElim_16 (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [aevalIdentity_631, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [aevalIdentity_631, hAevalIdentity_74 r hr]
      simp
  · right
    refine ⟨polynomialMvPolynomial_97 μ, aevalEqEvalEval.1.trans (Nat.sub_le _ _),
      fun k => MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.sub_le _ _) (aevalEqEvalEval.2 k), hAevalDistinct_8, ?_⟩
    intro y hy
    by_contra hNeInProof
    apply hS
    refine (aevalElim_16 (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [aevalIdentity_631, Polynomial.eval_map_algebraMap]
      exact hNeInProof
    · intro r hr
      rw [aevalIdentity_631, hAevalIdentity_74 r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          inlInr_66) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end Arithmetic.Variants.Toolkit.ParameterDependence.AlgebraicClosureTotalDegreePowTheory
