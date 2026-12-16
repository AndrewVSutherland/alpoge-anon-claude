import P.AbcPolynomialMethod.ExplicitFieldCounting.PowLePowLeftNlina
import P.AbcPolynomialMethod.FieldCountingCorollaries.ClassGroupTorsionWithCondition
import P.AbcPolynomialMethod.ExplicitFieldCounting.CoreCondition
import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith
import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith2
import P.AbcPolynomialMethod.FieldCountingCorollaries.DvdCore
import P.AbcPolynomialMethod.FieldCountingCorollaries.HcardPDivisibility
import P.AbcPolynomialMethod.FieldCountingCorollaries.Subfields3
import P.AbcPolynomialMethod.FieldCountingCorollaries.SubfieldsFinrank
import P.AbcPolynomialMethod.FieldCountingCorollaries.Subfields2
import P.AbcPolynomialMethod.FieldCountingCorollaries.DiscrNatAbs
import P.AbcPolynomialMethod.ExplicitFieldCounting.DiscriminantGenerated
import P.AbcPolynomialMethod.FieldCountingCorollaries.MapDvdIdeal
import P.AbcPolynomialMethod.FieldCountingCorollaries.NormalClosureAlgebraicClosure
import P.AbcPolynomialMethod.FieldCountingCorollaries.MvPolynomialValuation
import P.AbcPolynomialMethod.FieldCountingCorollaries.PushNot
import P.AbcPolynomialMethod.FieldCountingCorollaries.HunifValuationLeOneIff
import P.AbcPolynomialMethod.FieldCountingCorollaries.ExplicitBounds

section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory Arithmetic.Variants.ExplicitInequalities.Torsion CountingFieldsBounds.IsAlgClosedCharZeroCondition_6

theorem countsFiveExponentials_4 (k : DualDualConditionExpansionData) (count : IsAlgClosedCharZeroCondition_6.ExpCardCondition_4 towerInProof_9) :
    CountsFiveExponentials := by
  have core := IsAlgClosedCharZeroCondition_6.dvdCore _ CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.mapDvdIdeal
      (IsAlgClosedCharZeroCondition_6.discriminantGenerated IsAlgClosedCharZeroCondition_6.explicitBoundsCountingFieldsBounds _ k.discriminant k.generated count)
  have h : UnramifiedOutsideWith fiveExponentialsConstant := fun d g m hm =>
    ArithmeticCondition_3.atMost (core d g m hm) subset_rfl
        (CountingFieldsBounds.powBoundInProof_156 (twoPos_3.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, IsAlgClosedCharZeroCondition_6.hcardPDivisibility _ h, IsAlgClosedCharZeroCondition_6.castNonnegIcc _
      (IsAlgClosedCharZeroCondition_6.hcardPDivisibility _ h),
    IsAlgClosedCharZeroCondition_6.subfieldsFinrank _ (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.normalClosureAlgebraicClosure
        CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.pushNotInProof_12 CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.multisetEquivEquiv) h,
            fun d l g hl K _ _ hK =>
      (IsAlgClosedCharZeroCondition_6.discrNatAbs_4 _ (IsAlgClosedCharZeroCondition_6.rootRoots _
          CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.hunifValuationLeOneIff CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.explicitBounds_60 h) d
              l g hl K hK).trans
        (CountingFieldsBounds.powBoundInProof_156 (twoPos_3.2 d l g) (abs_nonneg _) _)⟩

theorem countsFiveExponentials (k : DualDualConditionExpansionData) (s : BirationalData) (submoduleLeSum : NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt) :
    CountsFiveExponentials :=
  have clusterInProof := s.clusterInProof k.bGt k.short
      (s.frames s.cut (s.step s.matrixCard (s.mvPolynomialInProof_4 k.idealNeZero) k.mono s.height submoduleLeSum))
  have linear := s.linear k.bGt (s.speed k.bGt k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.ringHomIff k.bGt (k.roots.roots k.bGt)))
  countsFiveExponentials_4 k (powLePowLeftNlina k.mvPolynomialInProof_64 linear
    (s.normLePadicAlgCl k.roots.powDvdIdeal k.roots.polynomialUniv k.roots.split
    (s.integral k.maximalIdealEqLog k.radical k.roots.powDvdIdeal k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.bGt clusterInProof s.idxMin)))

end ExplicitBounds.CountingFieldsBounds.TowerConstants
