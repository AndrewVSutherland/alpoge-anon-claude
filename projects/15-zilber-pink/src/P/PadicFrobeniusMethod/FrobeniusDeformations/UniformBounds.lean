import P.PadicFrobeniusMethod.FrobeniusDeformations.TransitionMap
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module

set_option autoImplicit false
namespace PureShimura.PadicFrobenius.X
theorem subringInProof_24 (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) : subringInProof_10 Ni := subringGt_3.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := matrixZModEqOne f; let ⟨v, u, t⟩ := B.mulIdentity_110 s f.2.1 (B.submoduleIff_12.1 (B.kMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 m))
  ⟨v, B.addBound_29 topEquivFin e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩
variable (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (w : SubringCountableCondition)
include ty nat idealIdentity fb w
theorem monoSubfield_2 : CoprimeMatrixCondition_2 := monoInProof_6 (subfieldInProof_5 ty nat idealIdentity fb w)
theorem subfieldNat_2 : NumberFieldMulVecCondition := linearIndependentMemSubmodule (subfieldInProof_5 ty nat idealIdentity fb w)
theorem finrankBoundSubfieldMap (leRflUnit : SubalgebraForAllDataCondition_3) : SubmoduleIsHomogeneousCondition → SubringFinrankIdentityCondition → MatMatrixCondition := finrankBound_12 (subfieldInProof_5 ty nat idealIdentity fb w) (subringInProof_181 w leRflUnit)
variable (finrankIdentityNeZero : PrimeLiftCondition) (bothIdealIdentity : DerivationConditionMvPowerSeries) (etaleLamMatrix : MatrixOverCondition_2)
include finrankIdentityNeZero bothIdealIdentity etaleLamMatrix
theorem subringSubfield_4 : CoprimeMatrixCondition_3 := depGtMono (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix
variable (ofRealEqZero : CoprimeMvPolynomialCondition) (twoPosMono : MatrixConditionMonotoneCondition) (den : MatrixConditionCondition_6)
include ofRealEqZero twoPosMono den
theorem subringSubfield_5 : CoprimeExistsSingleCondition_2 := existsExistsSingle (subringInProof_189 (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den)
theorem xIdentitySubringMap : SubalgebraEndCondition_3 → CoprimeFrameCondition := xIdentity_22 (subringInProof_189 (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den)
theorem subringSubfieldMap : SubalgebraEndCondition_3 → SubmoduleIsHomogeneousCondition → SubringFinrankIdentityCondition → AddSubgroupMatrixCondition → MvPolynomialSubalgebraCondition := depGtSubring_2 (subringInProof_189 (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den)
theorem uniformBounds_58 (exs : SubalgebraEndCondition_3) (natIdealIdentity : SubringFinrankIdentityCondition) (leRflUnit : SubalgebraForAllDataCondition_3) (aut : ChevalleyGroups.SubfieldCountableCondition) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) : BoxConditionLamCondition :=
  tow (subringInProof_189 (subringInProof_199 (subfieldInProof_5 ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den) exs natIdealIdentity (subringInProof_181 w leRflUnit) (valuationBound_5 (subfieldInProof_5 ty nat idealIdentity fb w) aut) (subringInProof_24 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin)

end PureShimura.PadicFrobenius.X
