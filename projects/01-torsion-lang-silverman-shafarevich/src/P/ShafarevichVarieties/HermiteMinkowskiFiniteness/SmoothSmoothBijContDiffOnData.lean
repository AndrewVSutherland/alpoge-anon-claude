import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace SmoothHypersurfaces

namespace InductionOnAdjoinFgNotCountableTheory

theorem gEqInl (up : CharZeroFiniteDimensionalCondition_7) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : ValuationFilterCondition_3 A) : ValuationFilterCondition_3 B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def SmoothSmoothBijContDiffOnData (K : Type) [Field K] : Prop := ValuationFilterCondition_3 K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem polynomialIdentity_2 (up : CharZeroFiniteDimensionalCondition_7) (st : RatFuncCondition) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : SmoothSmoothBijContDiffOnData k) :
    SmoothSmoothBijContDiffOnData k⟮x⟯ := by
  obtain ⟨smImpl, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ smImpl, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨gEqInl up e.toAlgHom.toRingHom e.surjective (st k smImpl), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end InductionOnAdjoinFgNotCountableTheory

theorem intermediateFieldInductionOnAdjoin : SmoothHypersurfacesCondition_2 → CharZeroFiniteDimensionalCondition_7 → RatFuncCondition → CharZeroIntermediateFieldCondition_21 := by
  intro q up st K _ _ fg
  have h : InductionOnAdjoinFgNotCountableTheory.SmoothSmoothBijContDiffOnData (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => InductionOnAdjoinFgNotCountableTheory.SmoothSmoothBijContDiffOnData L) ?_ (fun L x h => InductionOnAdjoinFgNotCountableTheory.polynomialIdentity_2 up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨InductionOnAdjoinFgNotCountableTheory.gEqInl up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact InductionOnAdjoinFgNotCountableTheory.gEqInl up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end SmoothHypersurfaces
