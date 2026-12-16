module
public import P.AbcRelativeForms.MinimalPolynomialModels.Tower
public import P.AbcRelativeForms.PadicValuations.Polynomial
public import P.AbcRelativeForms.MinimalPolynomialModels.MulHeight
public import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix
public import P.AbcRelativeForms.PadicValuations.Hcols
public import P.AbcRelativeForms.PadicValuations.Factorial
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrix2
public import P.AbcRelativeForms.MinimalPolynomialModels.BasisFinBasisOfFinrankEq
public import P.AbcRelativeForms.MinimalPolynomialModels.HcoefOneLePow
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrix
public import P.AbcRelativeForms.PadicValuations.Range
public import P.AbcRelativeForms.PadicValuations.ToRingHomToAlgebra
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrix3
public import P.AbcRelativeForms.PadicValuations.FalseEqTrueReduceIte
public import P.AbcRelativeForms.PadicValuations.PowIdentityHcoord
public import P.AbcRelativeForms.PadicValuations.ExistsNeZeroOfSumNeZeroExistsMax
public import P.AbcRelativeForms.PadicValuations.SubNeZeroMapOne
public import P.AbcRelativeForms.PadicValuations.InlInrFactorial
public import P.AbcRelativeForms.PadicValuations.FactorialPos
public import P.AbcRelativeForms.PadicValuations.NormNormNeZeroIff
public import P.AbcRelativeForms.PadicValuations.HeightOneSpectrum
public import P.AbcRelativeForms.PadicValuations.FinrankFinrankPos
public import P.AbcRelativeForms.PadicValuations.ValuationValuationIdentity
public import P.AbcRelativeForms.PadicValuations.EquivPerm
public import P.AbcRelativeForms.PadicValuations.HeightOneSpectrum2

@[expose] public section

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide

def arithmeticInProof_20 : ℕ → ℕ :=
  arithmeticSubmoduleMatrix_27 (fieldExchange (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof
    MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10)

def finrankBoundTower (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finrankBound_6 (towerInProof_5 PrimeCharPCondition.arithmeticSubmoduleMatrix_3 NumberFieldLogHeightCondition_5.mulHeightInProof arithmeticInProof_20 fun b => zilberPinkHeightsIdentity (submoduleExtInl b))
    (fun b m => 2 * finrankBoundSize submoduleExtInl finrankBound_3 b m) d n

theorem infinitePlaceMult_5 : NumberFieldIsGaloisCondition_2 :=
  finrankPosCard arithmeticSubmoduleMatrix_53 BlowupSubstitution.hoverIntermediateField toRingHomToAlgebra_2 (inlInrFactorial arithmeticSubmoduleMatrix_55 falseEqTrueReduceIte powIdentityHcoord existsNeZeroOfSumNeZeroExistsMax subNeZeroMapOne)
    factorialCastNeZero normNormNeZeroIff_2 toRingHomToAlgebra finrankFinrankPos_19 finrankCastPos_4

theorem natDegreeInProof_26 : HermiteCondition PrimeCharPCondition.arithmeticSubmoduleMatrix_3 ArithmeticSubmoduleMatrixCondition_2 := fun _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
  PrimeCharPCondition.leAddLeftLeAddRight powLePowRightTotalDegreeNeg finrankBoundFinrankNonneg arithmeticSubmoduleMatrix_10 hcoefOneLePow natDegreeInProof aevalDerivation_2 hG S hd hX
    hdb hrel

theorem rangeInProof_115 : HermiteCondition (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) NumberFieldLmulCharpolyCondition := fun _ hG =>
  FinrankBotMulRelfinrankEqSelfTheory.oneLePowTransLe basisFinBasisOfFinrankEq arithmeticSubmoduleMatrix_10 finrankBoundFinrankNonneg hcoefOneLePow arithmeticSubmoduleMatrix_45
    (fun G _ h => haveIFiniteDimensional_2 G h) hG

theorem aevalIdentitySize : HermiteCondition SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof MinpolyNatDegreeCondition_2 := by
  intro G hG X b s Θ 𝒟 v j hX hsbImpl hΘ hdegImpl hvImpl h₁ h₂
  obtain ⟨P₀, hP₀, hs, hPv⟩ :=
    SumImageSumLeSumOfSubsetOfNonnegTheory.pNeAeval finrankBoundFinrankNonneg aevalDerivation_3 aevalDerivation_2 v hX hsbImpl hΘ hdegImpl hvImpl
  obtain ⟨P, hPs, hMulIdentity_36, hn, hj⟩ := SumImageSumLeSumOfSubsetOfNonnegTheory.aevalIdentity_205 mvPolynomialInductionOn_4 𝒟.D v j h₁ h₂ hX P₀ hP₀ hs hPv
  exact ⟨P, SumImageSumLeSumOfSubsetOfNonnegTheory.sizeInProof_2 hX hPs (hG b), hMulIdentity_36, hn, hj⟩

theorem abcStatementSharpInequalityAt_3 {zilberPinkHeightsIdentity : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hV : ModelCardCondition zilberPinkHeightsIdentity finrankBound_3) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBoundTower zilberPinkHeightsIdentity finrankBound_3 d n) :=
  abcStatementGtFinrankBound hV natDegreeInProof_26 (fun _ hG => NumberFieldLogHeightCondition_5.equivFinOfCardEqAlgHom basisFinBasisOfFinrankEq hG)
    (fieldExchangeField rangeInProof_115 aevalIdentitySize
      (MinpolyDivEqOfIsIntegrallyClosedTheory.haveIFiniteDimensional_3 finrankBoundFinrankNonneg aevalDerivation_3 aevalDerivation_2 fun _ => le_rfl))
    infinitePlaceMult_5 d n

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
