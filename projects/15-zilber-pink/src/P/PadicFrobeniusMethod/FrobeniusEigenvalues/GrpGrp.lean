import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CoprimeMulRightRightDivisibleHull
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RelativeInequalityAt
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SelGrp3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelGrp
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open SpecialPointFrobenius (rtImpl finiteRangeSubset)
variable {p n : ℕ} {δ : FlipCondition n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (grp : MvPolynomialTopCondition_7) (red : MvPolynomialTopCondition_5) (rat : MvPolynomialTopCondition_20) (elimBound : SubringCountableCondition) (logPos_2 : MvPolynomialTopCondition_37) (withLpEqStar : MvPolynomialTopCondition_21)
include fractionRingAlgebraMap l2Impl s3Impl cardGt grp red rat elimBound logPos_2 withLpEqStar
theorem grpGrp_2 (cn : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.BinaryPolynomialTopCondition) (rangeLeStar : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.SubringRelativeInequalityAtCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MvPolynomialTopCondition_161 :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, existsBasisRepr⟩ := red D C g s
  obtain ⟨c3Impl, -, matrixEqQ⟩ := rat D C g s
  obtain ⟨ofNatCond, -, logPos_2⟩ := logPos_2 D C g s
  obtain ⟨ofNatCond_2, -, fin⟩ := selGrp_5 grp red rat elimBound D C g s
  obtain ⟨dvdRflAlg, powDivisibility_2, withLpEqStar⟩ := withLpEqStar D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + 3 < p) => cn D C p e (by omega) c1 c2 c3Impl ofNatCond ofNatCond_2 (grp' p e eg (by omega))
    (existsBasisRepr p e eg (by omega)) (matrixEqQ p e eg (by omega)) (logPos_2 p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + c3Impl + 2 * ofNatCond + ofNatCond_2 + dvdRflAlg + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe b1Impl b2Impl =>
    rangeLeStar D C p e (by omega) _ c1 c2 dvdRflAlg (derivationEqTop D _ s g.factorialBound).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (existsBasisRepr p e eg (by omega)) powDivisibility_2
      (withLpEqStar p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe b1Impl b2Impl _ (by omega)⟩
theorem grpGrp (cn : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.BinaryPolynomialTopCondition) (rangeLeStar : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.SubringRelativeInequalityAtCondition_2) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MvPolynomialSubringCondition_17 :=
  fun r₀ c₁ tendstoGtAtTop _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, existsBasisRepr⟩ := red D C g s
  obtain ⟨c3Impl, -, matrixEqQ⟩ := rat D C g s
  obtain ⟨ofNatCond, -, logPos_2⟩ := logPos_2 D C g s
  obtain ⟨ofNatCond_2, -, fin⟩ := selGrp_5 grp red rat elimBound D C g s
  obtain ⟨dvdRflAlg, powDivisibility_2, withLpEqStar⟩ := withLpEqStar D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + 3 < p) => cn D C p e (by omega) c1 c2 c3Impl ofNatCond ofNatCond_2 (grp' p e eg (by omega))
    (existsBasisRepr p e eg (by omega)) (matrixEqQ p e eg (by omega)) (logPos_2 p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 D.n) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun z : ℕ => PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.subringMvPowerSeries_2 D.n (PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.ofRealIdentity_4 D.n) = z :=
    .intro _ (b := by unfold PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.subringMvPowerSeries_2 PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.polynomialInProof_5 PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.subringInProof_20 PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.ofRealIdentity_4 PureShimuraBounds.EvalMatrixSingleCondition.K; infer_instance) rfl
  exact ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + 3 + (c₁ + (1 + (2 * ofNatCond + ofNatCond_2 + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    rangeLeStar D C p e (by omega) _ c2 dvdRflAlg r₀ c₁ _ (derivationEqTop D _ s g.factorialBound).1 (k p e eg (by omega)) (existsBasisRepr p e eg (by omega)) (withLpEqStar p e eg (by omega)) tendstoGtAtTop
      (hz ▸ Nat.le_add_left _ _)⟩
end PureShimura.PadicFrobenius.hMap_11
