import P.PadicFrobeniusMethod.FrobeniusDeformations.UniformBounds
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MvPolynomialTopCondition2
import P.PadicFrobeniusMethod.FrobeniusDeformations.TransitionMap2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
namespace PureShimura.PadicFrobenius.X
theorem mvPolynomialTop_33 (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 7)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) Ni := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( mvPolynomialTop_13.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := matrixZModEqOne f; let ⟨v, u, t⟩ := B.mulIdentity_110 s f.2.1 (B.submoduleIff_12.1 (B.kMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 m))
  ⟨v, B.subalgebraBound_5 topEquivFin e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩)
variable (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (w : SubringCountableCondition)
include ty nat idealIdentity fb w
theorem matrixSubringNat_2 : MvPolynomialTopCondition_45 := mvPolynomialTop_16 (matrixSubring ty nat idealIdentity fb w)
theorem matrixSubringNatMap_6 (leRflUnit : SubalgebraMvPolynomialCondition) : MvPolynomialTopCondition_5 → MvPolynomialTopCondition_11 → MvPolynomialTopCondition_48 := mvPolynomialTop_18 (matrixSubring ty nat idealIdentity fb w) (mvPolynomialTop_10 w leRflUnit)
variable (finrankIdentityNeZero : PrimeLiftCondition) (bothIdealIdentity : MvPolynomialTopCondition_14) (etaleLamMatrix : MvPolynomialTopCondition_33)
include finrankIdentityNeZero bothIdealIdentity etaleLamMatrix
variable (ofRealEqZero : MvPolynomialTopCondition_32) (twoPosMono : MvPolynomialTopCondition_27) (den : MvPolynomialSubringCondition_6)
include ofRealEqZero twoPosMono den
theorem matrixSubringNatMap_4 : MvPolynomialTopCondition_34 → MvPolynomialTopCondition_52 := mvPolynomialTop_30 (mvPolynomialTop_14 (mvPolynomialTop_9 (matrixSubring ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den)
theorem matrixSubringNatMap_5 : MvPolynomialTopCondition_34 → MvPolynomialTopCondition_5 → MvPolynomialTopCondition_11 → MvPolynomialTopCondition_7 → MvPolynomialTopCondition_51 := mvPolynomialTop_26 (mvPolynomialTop_14 (mvPolynomialTop_9 (matrixSubring ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den)
theorem matrixSubringNat_3 (exs : MvPolynomialTopCondition_34) (natIdealIdentity : MvPolynomialTopCondition_11) (leRflUnit : SubalgebraMvPolynomialCondition) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) : MvPolynomialTopCondition_50 :=
  mvPolynomialTop_24 (mvPolynomialTop_14 (mvPolynomialTop_9 (matrixSubring ty nat idealIdentity fb w) finrankIdentityNeZero bothIdealIdentity) etaleLamMatrix ofRealEqZero twoPosMono den) exs natIdealIdentity (mvPolynomialTop_10 w leRflUnit) (mvPolynomialTop_4 (matrixSubring ty nat idealIdentity fb w) aut) (mvPolynomialTop_33 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin)
end PureShimura.PadicFrobenius.X
