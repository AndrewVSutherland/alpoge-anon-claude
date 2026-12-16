import P.SiegelThetaBounds.IntegralClosureBounds.ArithmeticPoints
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing
import P.SiegelThetaBounds.IntegralClosureBounds.ConstantSizeC

set_option autoImplicit false

namespace MixedSiegelBounds.G
open SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.G

theorem arithmeticPoints_3 (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) : H.MvPolynomialContainsSpecialLinear_2 (iteratedTower 20) :=
  leMulOfPosRight p1 (Arithmetic.PointsImpl.hcardHv Arithmetic.AllDegreesForm.UniformVojtaSteps.valueNonnegUnfold _ Arithmetic.PointsImpl.towerCondition) fun Z hZImpl => by
    have e : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) hZImpl
    beta_reduce
    rw [e]
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem rBoundCardNe (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) : H.SubringNumberFieldCondition_6 := fun g M l R f =>
  have hM : M ≤ R := (rBound 95 M).trans f.1
  (HMFractAddFloorTheory.cardNe h0 (l.arithmeticAllDegreesForm_3.mono hM) f.2 l.1 hM (l.aDvdM (N.factorialBoundPos_2 _ g)
    (up (factorialBoundPolynomialIdentityLe_2 subgroupSize (subringInProof.factorialBound g) (Nat.le_add_right _ _) (subalgebraBound (subringInProof.factorialBound g)))))).mono (up le_rfl)

theorem subsemiringDepEqMul (h : OptimalSubvarieties.ThetaGaloisOrbits.InfinitePlaceMvPolynomialCondition_2 7) : H.IdealValuationSubringCondition := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end MixedSiegelBounds.G
