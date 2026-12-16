module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CorollariesCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.RangeCoprime
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.FilterTendsto
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegree
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomMapC
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CoeffEqCOfNatDegreeEqZero
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.SquarefreeCoeff
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.TendstoCorollaries
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticFunctionMoebiusMap
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.DvdReflFind
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ValueNonneg
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MonomialMulMonomialXPowEqMonomial
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticRangeCoeff
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldMvPolynomial
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MvPolynomialAlgebraMap2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.HbAbcStatement
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldCorollaries
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IocSqrt
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MonomialMulMonomialXPowEqMonomial2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticRangeCoeff2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldMatrixZMod
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MvPolynomialAlgebraMap
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ADivisibility
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PrimeFactors
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccIdentitySumSubDistrib
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.LtOrGeLeftNeZeroOfMul
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MaxLeMaxRight
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.HSRange
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.DivAddModModLt
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MulSumSumSubDistrib
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IocCondition2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.BddBelowRange
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PrimeArithmeticFunction
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NotInfiniteLogBound
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NeZeroIoc
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.RangeFilter
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeOnePos
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.LeftNeZeroOfMulCastAbs
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatAbsMapProd
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.ArithmeticLogDiscr
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PosUnfold
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldCardProduct
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.LeadingCoeffMulNeZero
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.HleadLeadingCoeff
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PrimorialZeroNotPrimeZero
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.MaxRange
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldSubalgebraEnd
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.SubalgebraEndPolynomial
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.AlgebraMapRoots
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IocCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CardPowersetCardLeCardOfInjOn
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldSquarefreeNatAbs
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeRange
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldArithmetic
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldArithmetic2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.StrongInductionOnEqZeroOrPos

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

theorem iocConditionPosUnfold : CastRingHomSeparableCondition_17 :=
  iocCondition_2 (iccIdentitySumSubDistrib natAbsNatAbsNeZero_2 cardPowersetCardLeCardOfInjOn) (iocSqrt dvdReflFind)
    (mulSumSumSubDistrib divAddModModLt) divAddModModLt (leadingCoeffMulNeZero unfoldCardProduct haHb hleadLeadingCoeff posUnfold)
    maxLeMaxRight (arithmeticFunctionMoebiusMap iocCondition_3) iocCondition_3

theorem maxRangeUnfoldCorollaries : CastRingHomSeparableCondition_18 :=
  natDegreeRange_3 maxRange_6 unfoldSubalgebraEnd subalgebraEndPolynomial unfoldCorollaries natAbsMapProd

theorem natDegreeRangeFilter : CastRingHomSeparableCondition_19 :=
  notInfiniteLogBound (natDegreeInProof_12 rangeFilter_33 (leadingCoeffMulNeZero unfoldCardProduct haHb hleadLeadingCoeff
    posUnfold)) hSRange (primeTotient (leadingCoeffMulNeZero unfoldCardProduct haHb hleadLeadingCoeff
    posUnfold)) neZeroIoc summableOfNonnegOfLe

theorem unfoldArithmetic {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (n + 1) δ A) :
    NatDegreeCastRingHomCondition n δ A :=
  leftNeZeroOfMulKey unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2 unfoldArithmetic_4 hbAbcStatement arithmeticLogDiscr hn hF

theorem mulLeNatDegree_2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤ C * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree A / 2) :=
  mulLeNatDegree unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2 unfoldArithmetic_4 hbAbcStatement arithmeticLogDiscr
    unfoldCastRingHom maxRangeUnfoldCorollaries strongInductionOnEqZeroOrPos iocConditionPosUnfold hsep hr hk hF

theorem primeSquarefree_2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : LocallySquarefreeOnUnits f) {A : ℝ} (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  primeSquarefree unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2 unfoldArithmetic_4 hbAbcStatement
    arithmeticLogDiscr unfoldCastRingHom maxRangeUnfoldCorollaries strongInductionOnEqZeroOrPos natDegreeRangeFilter hsep hr hl hF

theorem filterPos_2 (separableInProof_21 : CoprimeFilterCondition) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (LocallySquarefreeOnUnits f → 0 < c) ∧ Filter.Tendsto (cardTotient f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (rangePrime f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  filterPos unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2 unfoldArithmetic_4 hbAbcStatement
    arithmeticLogDiscr unfoldCastRingHom maxRangeUnfoldCorollaries strongInductionOnEqZeroOrPos
    (bddBelowRange_2 primorialZeroNotPrimeZero filterTendsto (natDegreeInProof_12 rangeFilter_33
      (leadingCoeffMulNeZero unfoldCardProduct haHb hleadLeadingCoeff posUnfold)))
    (primeTotient (leadingCoeffMulNeZero unfoldCardProduct haHb hleadLeadingCoeff posUnfold)) separableInProof_21 hsep hr hF

theorem unfoldArithmeticValueNonneg {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 d (n + 1) δ A) : NumberFieldFinrankCondition_209 d n δ A :=
  leTransLogNonneg_3 unfoldMvPolynomial_6 mvPolynomialAlgebraMap_9 leTransLogNonneg_4 arithmeticRangeCoeff unfoldArithmetic_5 valueNonneg_217
    hn hδ hA hF

theorem expLeAbcStatement {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : Arithmetic.BinaryForms.NumberFieldFinrankCondition_23 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (hNeInProof : b * Corollaries.rangeNatDegree g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (AbcStatement.naturalRadical (b * Corollaries.rangeNatDegree g a b).natAbs : ℝ) :=
  leftNeZeroOfMulCastAbs n δ A hn hδ hA (unfoldArithmetic (by omega) hF) g hg hsep B hB a b hab hNeInProof

theorem unfoldArithmetic_6 (h : ArithmeticCondition_252) : ArithmeticCondition_260 :=
  arithmeticInProof_241 unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2 unfoldArithmetic_4 hbAbcStatement
    arithmeticLogDiscr h

theorem explicitInequalitiesArithmetic (h : ArithmeticCondition_252) : Corollaries.AlgebraMapCondition_6.CastRingHomSeparableCondition_13 := ltOrGeLeftNeZeroOfMul (unfoldArithmetic_6 h)

theorem mulNeZeroIdeal (h : ArithmeticCondition_252) : Corollaries.CastRingHomSeparableCondition_2 :=
  natDegreeOnePos leftNeZeroOfMulCastAbs (unfoldArithmetic_6 h)

theorem corollariesInProof_314 (h : ArithmeticCondition_252) : Corollaries.AlgebraMapCondition_6.CastRingHomSeparableCondition_38 :=
  isCoprimeDvdEval unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2 unfoldArithmetic_4 hbAbcStatement
    arithmeticLogDiscr unfoldCastRingHom maxRangeUnfoldCorollaries strongInductionOnEqZeroOrPos natDegreeRangeFilter squarefreeCoeff aDivisibility_4 h

theorem corollariesInProof_313 (h : ArithmeticCondition_252) : Corollaries.AlgebraMapCondition_6.CastRingHomSeparableCondition_46 := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := castRingHomSeparable unfoldMatrixZMod mvPolynomialAlgebraMap_13 leTransLogNonneg_2 arithmeticRangeCoeff_2
    unfoldArithmetic_4 hbAbcStatement arithmeticLogDiscr unfoldCastRingHom maxRangeUnfoldCorollaries strongInductionOnEqZeroOrPos iocConditionPosUnfold
    (tendstoCorollaries unfoldCardProduct (leadingCoeffMulNeZero unfoldCardProduct haHb hleadLeadingCoeff posUnfold) maxLeMaxRight)
    unfoldSquarefreeNatAbs (coeffEqCOfNatDegreeEqZero natAbsNatAbsNeZero_2) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold Corollaries.AlgebraMapCondition_6.iccFilter_7
  congr 1

end Arithmetic.PolynomialAbcCorollaries
