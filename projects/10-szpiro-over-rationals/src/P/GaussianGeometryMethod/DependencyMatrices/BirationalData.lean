import P.AbcPolynomialMethod.AtomRules.Liouville
import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr
import P.GaussianGeometryMethod.UltralimitSequences.HeightTransfer
import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition2
import P.LocalDegreesAtPrimes.LipschitzStepBounds.LieSubringCondition
import P.GaussianGeometryMethod.UltralimitSequences.SubmoduleConditionCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.PostCarrier
import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

structure VarRepInlConditionLiouvilleData : Prop where
  var : SubmoduleConditionZSubmodule
  leAddRightGood : MaxConditionCardConditionCondition
  rep : InlCondition.HeightTransferSubmoduleCondition
  arithmeticArithmeticFilter : InlCondition.ArithmeticInlConditionCondition_2
  fib : PminBigOperatorsTheory.SubmoduleConditionCondition
  arithmeticInProof_71 : PminBigOperatorsTheory.ArithmeticCondition_74
  steps : BoundCondition.LieSubringCondition_2
  cardBound : UnivFilterCondition.SubmoduleConditionCondition_2
  exact : ValuationSubringMvPolynomial.PostCarrier
  uniformMordellCountSharpEqRoot : AtomRulesTheory.ArithmeticOrderReductionHypotheses_2

def ContainsSpecialLinearCardCondition_10 : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), ContainsSpecialLinearImpl n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ insertRange_5 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (insertRange_5 J t Q).card ≤ t ^ 3
def AuxiliaryConstantSubmoduleCondition : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
  (submoduleInProof_72 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ auxiliaryConstant m

def ArithmeticAllDegreesFormCondition_21 : Prop := VarRepInlConditionLiouvilleData → LamExpCondition
def SubmoduleConditionArithmetic_4 : Prop := VarRepInlConditionLiouvilleData → LamExpCondition → SubmoduleCondition_52
def SubmoduleConditionArithmetic : Prop := VarRepInlConditionLiouvilleData → LamExpCondition → SubmoduleCondition_52 → SubmoduleCondition_58
def SubmoduleConditionArithmetic_2 : Prop := VarRepInlConditionLiouvilleData → LamExpCondition → SubmoduleCondition_52 → SubmoduleCondition_57
def SubmoduleConditionArithmetic_3 : Prop := VarRepInlConditionLiouvilleData → LamExpCondition → SubmoduleCondition_52 → SubmoduleCondition_59
def HeightTransferDepConditionCondition_4 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8
def HeightTransferDepConditionCondition_3 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8 → ArithmeticCondition_7
def DepConditionCondition_30 : Prop := VarRepInlConditionLiouvilleData → SubgroupEquivCardCondition_2
def ArithmeticConditionTypCondition : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8 → FamDistCondition
def DepConditionCondition_29 : Prop := VarRepInlConditionLiouvilleData → TopBotCondition_5
def DepConditionCondition_31 : Prop := VarRepInlConditionLiouvilleData → TopBotCondition_6
def DepConditionCondition_11 : Prop := VarRepInlConditionLiouvilleData → TopBotCondition_6 → DepCondition_10
def HeightTransferCondition_6 : Prop := VarRepInlConditionLiouvilleData → PrimesLocCondition
def HeightTransferDepConditionCondition_2 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → StdLogCondition
def DepConditionHeightTransferCondition : Prop := VarRepInlConditionLiouvilleData → PrimesSubCondition_2
def DepConditionHeightTransferCondition_7 : Prop := VarRepInlConditionLiouvilleData → PrimesSubgroupEquivCondition
def DepConditionHeightTransferCondition_3 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3
def DepConditionHeightTransferCondition_6 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_4
def DepConditionHeightTransferCondition_5 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5
def DepConditionHeightTransferCondition_4 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → DepCondition_8
def DepConditionHeightTransferCondition_2 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → ArithmeticCondition_7 → DepStdCondition_4
def HeightTransferDepConditionCondition : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → ArithmeticCondition_8 → StdLogCondition → DepStdCondition
def DepConditionCondition_10 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → PrimesLocCondition → DepPrimesCondition
def DepConditionCondition_9 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → PrimesLocCondition → DepPrimesCondition → DepPrimesCondition_4
def DepConditionCondition_6 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_4 → SubgroupEquivCardCondition_2 → DepPrimesCondition_2
def DepConditionCondition_17 : Prop := VarRepInlConditionLiouvilleData → DepPrimesCondition_4 → DepPrimesCondition_5
def DepConditionCondition_4 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8 → DepPrimesCondition_4 → DepPrimesCondition_2 → DepPrimesCondition_5 → DepPrimesCondition_3
def DepConditionCondition_7 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → DepCondition_8 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → DepPrimesCondition_7
def DepConditionCondition_2 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_4 → TopBotCondition_5 → DepPrimesCondition_4 → DepPrimesCondition_9
def DepConditionCondition_5 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → DepPrimesCondition_6
def DepConditionCondition_8 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → TopBotCondition_6 → DepPrimesCondition_8
def DepConditionCondition_3 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_4 → TopBotCondition_5 → DepPrimesCondition_10
def DepConditionCondition_32 : Prop := VarRepInlConditionLiouvilleData → DepMatrixCondition_6
def DepConditionLiouvilleCondition_5 : Prop := VarRepInlConditionLiouvilleData → DepMatrixCondition_2
def DepConditionCondition_14 : Prop := VarRepInlConditionLiouvilleData → DepMatrixCondition_2 → DepSpecialisesElimCondition
def DepConditionCondition_13 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → ArithmeticCondition_8 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → DepMatrixCondition_3
def DepConditionCondition_12 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8 → ArithmeticCondition_7 → DepMatrixCondition_4
def DepConditionCondition_20 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → ArithmeticCondition_8 → DepMatrixCondition_4 → DepStdCondition_5
def DepConditionCondition_15 : Prop := VarRepInlConditionLiouvilleData → DepCondition_5 → ArithmeticCondition_8 → DepMatrixCondition_2 → DepCondition_7
def DepConditionCondition_19 : Prop := VarRepInlConditionLiouvilleData → DepSubCondition_2
def DepConditionCondition_26 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → SubgroupEquivCardCondition_2 → DepSubCondition_2 → DepSubCondition
def DepConditionCondition_21 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_7 → DepCondition_10 → DepCondition_7 → DepSubCondition_2 → DepSubgroupEquivCondition
def DepConditionCondition_22 : Prop := VarRepInlConditionLiouvilleData → DepSpecialisesElimCondition → DepSubCondition → DepSubgroupEquivCondition → DepForAllDataCondition
def DepConditionCondition_23 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8 → ArithmeticCondition_7 → DepForAllDataCondition → PrimesSubCondition_2 → DepIntegralIdentityCondition
def DepConditionCondition_16 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → ArithmeticCondition_7 → SubgroupEquivCardCondition_2 → FamDistCondition → DepDistCondition
def DepConditionCondition_18 : Prop := VarRepInlConditionLiouvilleData → ArithmeticCondition_8 → DepMatrixCondition_6 → DepForAllDataCondition → DepCondition_9
def DepConditionLiouvilleCondition_3 : Prop := VarRepInlConditionLiouvilleData → DepSubCondition → DepSubgroupEquivCondition → DepDepConditionCondition
def DepConditionLiouvilleCondition_6 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → DepCondition_5 → ArithmeticCondition_8 → ArithmeticCondition_7 → DepCondition_10 → DepMatrixCondition_3 → DepCondition_7 → DepSubCondition → DepSubgroupEquivCondition → ToBlocksCondition
def DepConditionLiouvilleCondition_4 : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → ArithmeticCondition_7 → DepCondition_10 → SubgroupEquivCardCondition_2 → FamDistCondition → PrimesSubgroupEquivCondition → DepForAllDataCondition → DepIntegralIdentityCondition → DepDistCondition → Liouville
def DepConditionLiouvilleCondition : Prop := VarRepInlConditionLiouvilleData → DepCondition_3 → SubgroupEquivCardCondition_2 → DepSubCondition → DepSubgroupEquivCondition → NumberFieldFinrankCondition
def DepConditionLiouvilleCondition_9 : Prop := VarRepInlConditionLiouvilleData → OrderReductionHypothesesDepCondition
def DepConditionLiouvilleCondition_2 : Prop := VarRepInlConditionLiouvilleData → DepStdCondition_2
def DepConditionLiouvilleCondition_8 : Prop := VarRepInlConditionLiouvilleData → OrderReductionHypothesesDepCondition → DepStdCondition_2 → DepOrderReductionHypothesesCondition
def DepConditionLiouvilleCondition_7 : Prop := VarRepInlConditionLiouvilleData → OrderReductionHypothesesDepCondition → DepStdCondition_2 → DepMatrixCondition_2 → DepStdCondition_3 → DepStdCondition_5 → DepCondition_9 → DepDepConditionCondition → ToBlocksCondition → Liouville → NumberFieldFinrankCondition → DepOrderReductionHypothesesCondition → StdOrderReductionHypothesesCondition
def ArithmeticAllDegreesFormCondition_19 : Prop := VarRepInlConditionLiouvilleData → ContainsSpecialLinearCardCondition_10
def ArithmeticCondition_508 : Prop := VarRepInlConditionLiouvilleData → AuxiliaryConstantSubmoduleCondition

structure BirationalData : Prop where
  liouvilleInProof_30 : ArithmeticAllDegreesFormCondition_21
  liouvilleInProof_74 : SubmoduleConditionArithmetic_4
  liouvilleInProof_77 : SubmoduleConditionArithmetic
  liouvilleInProof_78 : SubmoduleConditionArithmetic_2
  liouvilleInProof_76 : SubmoduleConditionArithmetic_3
  arithmeticCondition : HeightTransferDepConditionCondition_4
  liouvilleInProof_2 : HeightTransferDepConditionCondition_3
  liouvilleInProof_44 : DepConditionCondition_30
  liouvilleInProof_3 : ArithmeticConditionTypCondition
  liouvilleInProof_75 : DepConditionCondition_29
  liouvilleInProof_73 : DepConditionCondition_31
  liouvilleInProof_9 : DepConditionCondition_11
  liouvilleInProof_13 : HeightTransferCondition_6
  liouvilleInProof_17 : HeightTransferDepConditionCondition_2
  upperBound : DepConditionHeightTransferCondition
  linearIndependentFintypeCardLe : DepConditionHeightTransferCondition_7
  liouvilleInProof : DepConditionHeightTransferCondition_3
  liouvilleInProof_38 : DepConditionHeightTransferCondition_6
  liouvilleInProof_4 : DepConditionHeightTransferCondition_5
  liouvilleInProof_12 : DepConditionHeightTransferCondition_4
  liouvilleInProof_41 : DepConditionHeightTransferCondition_2
  pointRep : HeightTransferDepConditionCondition
  liouvilleInProof_14 : DepConditionCondition_10
  liouvilleInProof_15 : DepConditionCondition_9
  liouvilleInProof_11 : DepConditionCondition_6
  liouvilleInProof_16 : DepConditionCondition_17
  liouvilleInProof_40 : DepConditionCondition_4
  liouvilleInProof_42 : DepConditionCondition_7
  liouvilleInProof_36 : DepConditionCondition_2
  liouvilleInProof_34 : DepConditionCondition_5
  liouvilleInProof_39 : DepConditionCondition_8
  liouvilleInProof_37 : DepConditionCondition_3
  liouvilleInProof_72 : DepConditionCondition_32
  liouvilleInProof_25 : DepConditionLiouvilleCondition_5
  liouvilleInProof_32 : DepConditionCondition_14
  liouvilleInProof_19 : DepConditionCondition_13
  liouvilleInProof_33 : DepConditionCondition_12
  liouvilleInProof_22 : DepConditionCondition_20
  liouvilleInProof_20 : DepConditionCondition_15
  liouvilleInProof_35 : DepConditionCondition_19
  liouvilleInProof_8 : DepConditionCondition_26
  liouvilleInProof_7 : DepConditionCondition_21
  liouvilleInProof_10 : DepConditionCondition_22
  liouvilleInProof_21 : DepConditionCondition_23
  corner : DepConditionCondition_16
  liouvilleInProof_23 : DepConditionCondition_18
  liouvilleInProof_27 : DepConditionLiouvilleCondition_3
  congruence : DepConditionLiouvilleCondition_6
  liouville : DepConditionLiouvilleCondition_4
  reduction : DepConditionLiouvilleCondition
  liouvilleInProof_28 : DepConditionLiouvilleCondition_9
  othersInProof : DepConditionLiouvilleCondition_2
  liouvilleInProof_24 : DepConditionLiouvilleCondition_8
  liouvilleInProof_43 : DepConditionLiouvilleCondition_7
  liouvilleInProof_18 : ArithmeticAllDegreesFormCondition_19
  auxiliaryConstantUnfold : ArithmeticCondition_508

end Arithmetic.E.RuleSystemTransfer
