module
public import P.EffectiveLogDerivatives.AckermannBounds.JumpCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.EffectiveLogDerivatives TopologicalSpaceENNRealCondition HeightTransferImpl mvPolynomialMatrix

def AckCondition_8 : Prop := ValuationConditionLocalCondition ackInProof_4

def JumpConditionValuationCondition : Prop := JumpCondition 0 fun G => ValuationCondition G → ChainLiftValidData (jump^[2] G) (EtaleCoordinatesCardCondition G)

def JumpConditionCondition_14 : Prop := JumpCondition 4 EtaleCoordinatesPrimesCondition

def JumpConditionCondition_2 : Prop := JumpCondition 4 LamIdentityAbcStatementCondition

def JumpConditionCondition_6 : Prop := JumpCondition 8 MvPolynomialCardCondition_13

def JumpConditionCondition : Prop := JumpCondition 9 ArithmeticCondition_20

def JumpConditionCondition_8 : Prop := JumpCondition 10 MvPolynomialCardCondition_24

def JumpConditionCondition_3 : Prop := JumpCondition 10 PairCardCondition_2

def JumpConditionCondition_12 : Prop := JumpCondition 10 ArithmeticCondition_69

def JumpConditionLangCondition : Prop := JumpCondition 10 fun G => LangImpl.PairAlgebraicIndependentCondition_5 G G

def JumpConditionCondition_10 : Prop := JumpCondition 1 CharZeroAlgebraicIndependent

def JumpConditionCondition_11 : Prop := JumpCondition 1 PolynomialCardCondition

def JumpConditionCondition_9 : Prop := JumpCondition 1 FamAlgOfSizeCondition_2

def JumpConditionCondition_13 : Prop := JumpCondition 1 FamValuationSubringCondition

def JumpConditionCondition_4 : Prop := JumpCondition 1 NumberFieldMvPolynomialCondition_40

def JumpConditionCondition_7 : Prop := JumpCondition 1 NumberFieldMvPolynomialCondition_41

def JumpConditionCondition_5 : Prop := JumpCondition 1 EtaleCoordinatesAlgebraicCondition

def ArithmeticVariantsCondition_32 : Prop := ∀ (d : ℕ) (e C e' C' : ℕ → ℕ), (∀ n, e n ≤ e' n) → (∀ n, C n ≤ C' n) →
  IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_16 d e C → IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_16 d e' C'

def LangCondition_15 : Prop := LangImpl.LiftCondition_236

def ComputableCondition_89 : Prop := Computable jumpAck

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
