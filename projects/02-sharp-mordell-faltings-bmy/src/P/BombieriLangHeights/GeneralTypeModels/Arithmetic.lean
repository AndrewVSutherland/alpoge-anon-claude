import P.BombieriLangHeights.GeneralTypeModels.BirationalData
import P.BombieriLangHeights.IdealSheafHeights.ParametersValueIdentity
import P.BombieriLangHeights.GeneralTypeModels.OfAlgebraMapEqSubsingleton
import P.BombieriLangHeights.GeneralTypeModels.BasisDualBasis
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective

namespace Arithmetic.DivisorialModels
open AbcStatement Arithmetic.V Arithmetic.V.SchemeSetting Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

theorem compactnessRegSpecialise : DomIntegralIdentityFinFaceData where
  isAlgebraicAdjoin := SpaceAnalyticAtCondition.simpleMatrix SpaceAnalyticAtCondition.strictValuation SpaceAnalyticAtCondition.valuationMapMul SpaceAnalyticAtCondition.derivationEqn
  closure := SpaceAnalyticAtCondition.formallyEtaleAlgebraicClosure
  dual := DerivationCharZeroTheory.dualCondition
  monic := EffectiveForm.Field.liftCondition_3
  count := PairForm.finrankIdentityFinitePlace
  trdeg := ofAlgebraMapEqSubsingleton
  basis := basisDualBasis
  evaluation := linearEquivOfBijective

theorem explicitInequalities_5 (p : BirationalData) : ExplicitInequalitiesImpl :=
  explicitInequalities CompleteVarieties.locInProof_2 AddAddOneLeAckFactorTheory.locInProof_2 CharZeroIntermediateFieldCondition_4.filterInProof_2 CompleteVarieties.finiteDimensionalLeDegree CompleteVarieties.IdealSheafHeights.comapBase compactnessRegSpecialise p
    goodHGArithmeticVariants hconstJumpBaseHG

theorem ackBound_18 (g : ℕ) : ackInProof g ≤ ack 17 (g + 5) := AddAddOneLeAckFactorTheory.jumpLeAck_4 3 g

theorem arithmeticInProof_217 {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : ExplicitHeights.EqnCondition_2 P m k u f) (i : Fin N) : ValuationSubringIsDivisorial P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem logFormsAreDivisorial {P : Pair} {m k : ℕ} {f : P.K} (h : P.AevalConditionMatrixDetCondition m k f) :
    ValuationSubringIsDivisorial P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := ExplicitHeights.existsElim P m k 1 (fun _ => f) fun _ => h
  arithmeticInProof_217 hu 0

end Arithmetic.DivisorialModels
