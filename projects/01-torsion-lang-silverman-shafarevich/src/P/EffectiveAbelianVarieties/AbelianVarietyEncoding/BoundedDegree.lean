import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition2
import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicNumbersCondition2

namespace ExplicitAbelianVarieties.AckCondition

open GaloisIsCommMonObjOfIsProperOfTheory NumberField BotLtDvdMulTheory RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory Height

def sumInProof_2 (H : ℕ) : ℕ := ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def towerConstFactorial (b n E : ℕ) : ℕ :=
  let Y := towerConstImpl E * (towerConstFactorial_2 b n * (towerConstFactorial_2 b n).factorial + towerConstFactorial_2 b n + 1)
  toRowsInProof ((sumInProof_2 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def factorialInProof_30 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (factorialInProof_17 (t * t)).factorial * (factorialInProof_17 (t * t)).factorial

def factorialInProof_52 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * factorialInProof_10 (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def factorialInProof_42 (t : ℕ) : ℕ := (factorialInProof_54 (factorialInProof_52 t)).factorial * t.factorial * t.factorial

def factorialInProof_43 (t : ℕ) : ℕ := factorialInProof_42 (t + (16 ^ t) ^ t * 16)

def factorialInProof_12 (b S : ℕ) : ℕ := factorialInProof_43 (factorialInProof_30 (S + 16 * b) + 2 * b)

def ackCondition_2 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def ackConditionFactorial (t : ℕ) : ℕ := ackCondition_2 (factorialInProof_56 t) + t * t

def ackCondition (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def factorialInProof_29 (n : ℕ) : ℕ := 3 ^ (ackCondition (n + 8) + n)

def factorialInProof_44 (b S k : ℕ) : ℕ :=
  factorialInProof_29 (factorialTowerConst (b + 8 + k.factorial) + S + (9 * b + (ackConditionFactorial (S + 16 * b + k)).factorial))

def factorialTowerConst_2 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (towerConstImpl D * (n * n.factorial + n + 1)) + (factorialInProof_4 (b + t) +
    3 ^ (towerConstImpl (factorialInProof_4 (b + t)) * (n * n.factorial + n + 1))) + (factorialInProof_44 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + ackCondition B

def factorialInProof_59 (b n S : ℕ) : ℕ := framesInProof_2 b n (factorialInProof_12 b S).factorial
  (factorialTowerConst_2 b n S (framesInProof b (factorialInProof_12 b S).factorial))

def factorialInProof_22 (b n S : ℕ) : ℕ :=
  let k := (factorialInProof_12 b S).factorial
  let B := factorialTowerConst_2 b n S (framesInProof b k)
  let D := framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def rangeFactorial_4 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := factorialTowerConst (b + 8 * factorialInProof_6 g + k.factorial) + factorialInProof_44 b S k + (g + g + 1 + 8 * factorialInProof_6 g)
  sumInProof_5 g (8 * factorialInProof_6 g) (3 ^ (ackCondition Y + Y)) * 2 ^ k.factorial ^ (g + g)

def sumInProof_8 (n : ℕ) : ℕ := sumInProof_2 (factorialInProof_38 n) * n ^ sumInProof_2 (factorialInProof_38 n)

def rangeFactorialFactorial (b n S : ℕ) : ℕ :=
  rangeFactorial_4 b S (factorialInProof_12 b S) * sumInProof_8 (3 ^ (2 * b * (2 * b)) + n + 3)

structure BoundedDegreeImpl (b n S : ℕ) : Prop where
  singleEqMul_2 : NumberFieldAlgebraicNumbersCondition_2 b n fun F => ∀ χ, AlgebraicNumbersCondition_2 χ →
    ∃ P, MatrixAlternatingPosDefComplexData F.complex P (factorialInProof_12 b S).factorial ∧ ∀ s, ComplexCondition (F.law s) (χ s) P P
  equations : ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    DimCondition_2 b n A → XIdentityAlgebraicNumbersCondition (factorialInProof_59 b n S) (logHeight₁ · ≤ factorialInProof_59 b n S) A
  classesTable : ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → DimCondition_2 b n A →
      ∃ m, ∃ c : SpacePtsConditionCondition (dim A) (factorialInProof_12 b S).factorial m,
        c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (factorialInProof_22 b n S) ∧ c.DenMinpolyCondition A
  classes : ∀ g ≤ b, MatrixCondition_8 g (min b n) n (rangeFactorialFactorial b n S)

def BoundedDegreeCondition_9 : Prop :=
  ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ b n E, factorialRange e C b ≤ E → BoundedDegreeImpl b n (towerConstFactorial b n E)

end ExplicitAbelianVarieties.AckCondition
