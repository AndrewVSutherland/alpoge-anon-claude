module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.SectorPacking
open MvPolynomial Arithmetic.Deduction.BinaryValues
open scoped Polynomial

def SectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def arithmeticDeduction (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def BijOnRangeCondition_2 (f : BinaryPolynomial) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α} (Set.range (Nat.cast : ℕ → ℚ))

def BinaryPolynomialTotalDegreeCondition_5 : Prop := ∀ (f : BinaryPolynomial) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → IsHomogeneousEvalCondition_2 f (arithmeticDeduction q) ∨ ArithmeticActionCondition f (arithmeticDeduction q)

def MatrixConditionQuantitativeCondition_2 : Prop := MatrixCondition_5 → QuantitativeImpl → BinaryPolynomialTotalDegreeCondition_5

def BinaryPolynomialTotalDegreeCondition_10 : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → finInf f 1 f.totalDegree a = 0 →
  AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) (IsHomogeneousEvalCondition_2 f)

def ArithmeticDeductionCondition_19 : Prop := BinaryPolynomialLamCondition → BinaryPolynomialTotalDegreeCondition_10

def SubmoduleMatrixCondition_3 : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) (IsHomogeneousEvalCondition_2 f) ∨ ValFrameCondition f

def FilterConditionCondition_10 : Prop := BinaryPolynomialTotalDegreeCondition_10 → BinaryPolynomialLamCondition_2 → FilterCondition → BinaryPolynomialIrrationalCondition_2 → BinaryPolynomialMinpolyCondition → BinaryPolynomialIrrationalCondition → SubmoduleMatrixCondition_3

def BinaryPolynomialTotalDegreeCondition_13 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), BijOnRangeCondition_2 f α → 3 ≤ f.totalDegree → IsHomogeneousEvalCondition_2 f (arithmeticDeduction α)

def ArithmeticDeductionCondition_14 : Prop := BinaryPolynomialCondition → BinaryPolynomialTotalDegreeCondition_5 → SubmoduleMatrixCondition_3 → BinaryPolynomialInjOnCondition → BinaryPolynomialLandauFewCondition_2 → BinaryPolynomialLandauFewCondition → BinaryPolynomialTotalDegreeCondition_13

def BinaryPolynomialEvalCondition_2 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), BijOnRangeCondition_2 f α → IsHomogeneousEvalCondition_2 f (arithmeticDeduction α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def ArithmeticDeductionCondition_20 : Prop := BinaryPolynomialAevalCondition → BinaryPolynomialEvalCondition_2

def BinaryPolynomialTotalDegreeCondition_8 : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), BijOnRangeCondition_2 f α → f.totalDegree ≤ 2

def EvalConditionCondition_3 : Prop := EvalCondition_3 → BinaryPolynomialTotalDegreeCondition_13 → BinaryPolynomialEvalCondition_2 → BinaryPolynomialTotalDegreeCondition_8

def PermEquivPermPhaseData : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), BijOnRangeCondition_2 f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def NcardCondition_5 : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def MeasurableSetAnalyticAtCondition : Prop := ∀ (f : BinaryPolynomial) (α : ℝ), BijOnRangeCondition_2 f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def ArithmeticCondition_149 : Prop := BinaryPolynomialInjOnCondition → PermEquivPermPhaseData → NcardCondition_5 → MeasurableSetAnalyticAtCondition

def SectorPackingCondition : Prop := BinaryPolynomialTotalDegreeCondition_8 → MeasurableSetAnalyticAtCondition → SectorPacking

structure BirationalData : Prop where
  numDen_5 : MatrixConditionQuantitativeCondition_2
  powBoundInProof_303 : ArithmeticDeductionCondition_19
  hRootFormHeight : FilterConditionCondition_10
  irrationalInvPos : ArithmeticDeductionCondition_14
  surjOnInProof : ArithmeticDeductionCondition_20
  totalDegreeInjOn : EvalConditionCondition_3
  conjugate : PermEquivPermPhaseData
  ncardCondition : NcardCondition_5
  hconjInjOn : ArithmeticCondition_149
  projectiveExistsDualEqOne_2 : SectorPackingCondition

theorem BirationalData.top (n : BirationalData) (h : BinaryValues.BirationalData) (J : matrixFderiv) (K : ArithmeticCondition_12) : SectorPacking := by
  have c := h.addIdentity_54 J
  have d := h.lamFinInf h.lamSupport
  have a := h.lamPolynomialBound h.lamSupport
  have g := h.hEvenHdense c h.matrixInl h.divNonnegRpowNonneg d
  have topIdentity_2 := h.hmultMulOne c h.matrixInl d h.rpowNonneg
  have starIdentity_2 := h.hcentSumBound c h.matrixInl h.rpowNonneg (h.hsuppPoly c) h.pderivFinsupp
  have t := h.lamLeOrGt h.monoHs h.transport h.lamNe h.lamHc h.corollariesInProof_5 g
    (h.cardCondition_11 c h.matrixInl h.divNonnegRpowNonneg d h.finInfCoeff h.notExistsNotLt) topIdentity_2 h.hprodAlgebraMap starIdentity_2 h.lamInProof_29
  have s := h.hEvenLam h.monoHs h.transport (h.lamOdd h.lamSupport) t
    (h.hcaseDen h.monoHs h.transport h.dIdentityMvPolynomial) h.lamNe h.lamHc h.keyCardGt
  have m := h.inrDegreeOf h.monoHs a h.hcaseExistsSupport h.transport s
    (h.lamLogBound h.monoHs (h.lamHtop a) h.hcaseExistsSupport h.addSubgroupLaurentPolynomial s)
  have o := (h.arithmeticDeduction_2 h.transport).1
  exact n.projectiveExistsDualEqOne_2 (n.totalDegreeInjOn h.imageEval (n.irrationalInvPos h.monoHs (n.numDen_5 h.transport m)
    (n.hRootFormHeight (n.powBoundInProof_303 h.lamSupport) h.corollariesInProof_5 g topIdentity_2 h.hprodAlgebraMap starIdentity_2) o
    (h.landauFew h.divNonnegRpowNonneg h.valuationLtOne_11 (h.addNonnegLogNonneg h.hgoodIocNonneg)) h.pushNotInProof_3)
    (n.surjOnInProof (h.submoduleBinaryPolynomial_2 K h.divNonnegRpowNonneg h.parameter h.maxInProof_16)))
    (n.hconjInjOn o n.conjugate n.ncardCondition)

end Arithmetic.Deduction.SectorPacking
