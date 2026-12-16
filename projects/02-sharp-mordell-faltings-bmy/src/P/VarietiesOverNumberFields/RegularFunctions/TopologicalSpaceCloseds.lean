import P.VarietiesOverNumberFields.RegularFunctions.OrderTheoryLemmas
import P.BombieriLangHeights.IdealSheafHeights.HOGermToFunctionField
import P.VarietiesOverNumberFields.RegularFunctions.IsSeparatedValuativeCommSq
import P.VarietiesOverNumberFields.RegularFunctions.HbestCovers
import P.VarietiesOverNumberFields.RegularFunctions.EmptyElim
import P.VarietiesOverNumberFields.RegularFunctions.GenericPointDimDistinct
import P.VarietiesOverNumberFields.RegularFunctions.Independent
import P.VarietiesOverNumberFields.RegularFunctions.FinrankBoundSupportIdentity
import P.VarietiesOverNumberFields.RegularFunctions.IntermediateFieldFgDef
import P.VarietiesOverNumberFields.RegularFunctions.HassocMaximalIdeal
import P.VarietiesOverNumberFields.RegularFunctions.HsurjHIspan
import P.VarietiesOverNumberFields.RegularFunctions.EqnAlgebraMap
import P.VarietiesOverNumberFields.RegularFunctions.EqnCoord
import P.VarietiesOverNumberFields.RegularFunctions.ToPointImpl
import P.VarietiesOverNumberFields.RegularFunctions.AlgebraMapPresheaf
import P.VarietiesOverNumberFields.RegularFunctions.SubmoduleSubfieldHspan
import P.VarietiesOverNumberFields.RegularFunctions.Coord
import P.VarietiesOverNumberFields.RegularFunctions.AbcStatement

namespace Arithmetic.CompleteVarieties
open Arithmetic.V.SchemeSetting Variety

theorem atlasLoc : NumberFieldEqnConditionCondition :=
  finiteDimensionalLeDegree.atlas locInProof_2.residueNeEval finiteDimensionalLeDegree.valueIdentity finiteDimensionalLeDegree.addSubgroupInProof_8 (finiteDimensionalLeDegree.arithmeticCondition_21 finiteDimensionalLeDegree.addSubgroupInProof_8)

theorem basisDerivation_4 : NumberFieldDimCondition := finiteDimensionalLeDegree.dualBasis finiteDimensionalLeDegree.rank locInProof_2.basis locInProof_2.dual

theorem arithmeticInProof_102 : NumberFieldAdjoinCondition := finiteDimensionalLeDegree.arithmeticInProof_102 finiteDimensionalLeDegree.maximalIdealEqLog

theorem arithmeticInProof_95 : NumberFieldAffineOpensCondition := finiteDimensionalLeDegree.arithmeticInProof_95 finiteDimensionalLeDegree.maximalIdealEqLog arithmeticInProof_102 finiteDimensionalLeDegree.weakInProof

theorem hbestCovers_2 : NumberFieldEqnConditionCondition_2 := hbestCovers finiteDimensionalLeDegree.maximalIdealEqLog arithmeticInProof_102 hOGermToFunctionField isSeparatedValuativeCommSq

theorem emptyElimAtlasLoc : NumberFieldIdealSheafDataCondition := emptyElim_3 atlasLoc hbestCovers_2

theorem valueIdentityAddSubgroup : ArithmeticCondition_192 :=
  genericPointDimDistinct finiteDimensionalLeDegree.valueIdentity finiteDimensionalLeDegree.addSubgroupInProof_8 (finiteDimensionalLeDegree.arithmeticCondition_21 finiteDimensionalLeDegree.addSubgroupInProof_8) finiteDimensionalLeDegree.rank locInProof_2.wedge

theorem eNNReal_5 : MatrixSiegelCondition_83 :=
  independentInProof finiteDimensionalLeDegree.maximalIdealEqLog atlasLoc basisDerivation_4 arithmeticInProof_102 arithmeticInProof_95 finiteDimensionalLeDegree.weakInProof_2 _ localResolutionDataNeZero.2.2.2

theorem atlasLocBasisDerivation : NumberFieldEqnCondition := finrankBoundSupportIdentity finiteDimensionalLeDegree.maximalIdealEqLog atlasLoc basisDerivation_4
  arithmeticInProof_102 arithmeticInProof_95 finiteDimensionalLeDegree.weakInProof_2 _ localResolutionDataNeZero.2.2.2

theorem iffDimAtlasLoc {k : Type} [Field k] [NumberField k] {V : Variety k} (A : V.Divisor) :
    A.AtTopDimCondition ↔ ∃ m σ, A.AlgebraicIndependentDimCondition m σ :=
  have dim := finiteDimensionalLeDegree.arithmeticCondition_33 finiteDimensionalLeDegree.weakInProof_5 finiteDimensionalLeDegree.weakInProof_3
  ⟨finiteDimensionalLeDegree.arithmeticCondition_29 dim atlasLoc basisDerivation_4 finiteDimensionalLeDegree.centre k V A,
    fun ⟨m, σ, h⟩ => intermediateFieldFgDef dim atlasLoc basisDerivation_4 finiteDimensionalLeDegree.centre k V A m σ h⟩

theorem addSubgroupAtlasLoc : NumberFieldCondition_41 :=
  eqnCoord_2 finiteDimensionalLeDegree.addSubgroupInProof_8 atlasLoc basisDerivation_4 fun _ _ _ _ A m σ h => (iffDimAtlasLoc A).2 ⟨m, σ, h⟩

theorem hsurjHIspan : IdealSheafDataIsStrictNormal := eqnAlgebraMap hsurjHIspan_2

theorem eNNRealRankMap : NumberFieldClosedsCondition → NumberFieldIdealSheafDataCondition_2 :=
  coordInProof_14 finiteDimensionalLeDegree.maximalIdealEqLog emptyElimAtlasLoc (finiteDimensionalLeDegree.arithmeticCondition_40 finiteDimensionalLeDegree.maximalIdealEqLog) valueIdentityAddSubgroup eNNReal_5
    atlasLocBasisDerivation finiteDimensionalLeDegree.weakInProof_2 finiteDimensionalLeDegree.rank hsurjHIspan addSubgroupAtlasLoc pointCondition
    algebraMapPresheaf_3 (submoduleSubfieldHspan finiteDimensionalLeDegree.maximalIdealEqLog zeroLocusChart emptyElimAtlasLoc addSubgroupAtlasLoc
      eNNReal_5 atlasLocBasisDerivation finiteDimensionalLeDegree.weakInProof_2)

theorem abcStatement_7 (h : NumberFieldClosedsCondition) : AbcStatement.SharpInequalityAtCondition :=
  elimHidealResidueIso (eNNRealRankMap h)

theorem abcStatement_4 (G : ℕ → ℕ) (h : NumberFieldPointCondition_2 G) : AbcStatement.SharpInequalityAtCondition :=
  abcStatement_7 ((finiteDimensionalLeDegree.arithmeticCondition_37 finiteDimensionalLeDegree.maximalIdealEqLog atlasLoc (fun _ _ _ _ A => (iffDimAtlasLoc A).1) basisDerivation_4
    finiteDimensionalLeDegree.rank locInProof_2.evaluation arithmeticInProof_102 arithmeticInProof_95 finiteDimensionalLeDegree.weakInProof_2 _ localResolutionDataNeZero.2.2.2 G).1 h)

theorem topologicalSpaceCloseds : ∃ (K D A : (toBaseDim_2 toBaseDim).Divisor)
    (hXIdentity_3 logDiscr submoduleSubfield_3 : (toBaseDim_2 toBaseDim).LocalHeight), K.IsHomogeneousEvalCondition ∧ D.IsClosedPresheafCondition ∧ A.AtTopDimCondition ∧
      D.supportIdentity_2 = (idealSheafData_2.support : Set schemeInProof_2) ∧ K.IsWeilFunction hXIdentity_3 ∧ D.IsWeilFunction logDiscr ∧
        A.IsWeilFunction submoduleSubfield_3 := by
  obtain ⟨K, hK⟩ := (valueIdentityAddSubgroup ℚ (toBaseDim_2 toBaseDim)).2
  obtain ⟨D, -, hD, supp⟩ := hsurjHIspan ℚ (toBaseDim_2 toBaseDim) _ xNePoint.1
  obtain ⟨A, -, hA⟩ := addSubgroupAtlasLoc ℚ toBaseDim
  obtain ⟨hXIdentity_3, wK⟩ := emptyElimAtlasLoc ℚ _ K
  obtain ⟨logDiscr, mvPolynomialWittVector_3⟩ := emptyElimAtlasLoc ℚ _ D
  obtain ⟨submoduleSubfield_3, hToOverEqSpecIdentity⟩ := emptyElimAtlasLoc ℚ _ A
  exact ⟨K, D, A, hXIdentity_3, logDiscr, submoduleSubfield_3, hK, hD, hA, supp, wK, mvPolynomialWittVector_3, hToOverEqSpecIdentity⟩

end Arithmetic.CompleteVarieties
