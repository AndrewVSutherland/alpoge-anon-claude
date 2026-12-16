import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def NumberFieldMvPolynomialCondition_143 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) → b ≠ 0 → rangeCoeff G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      rangeCoeff (mvPolynomialDvdAeval (j : 𝓞 F) G) num den ≠ 0 ∧ rangeCoeff (mvPolynomialDvdAeval (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, varLocalHeight ((mvPolynomialDvdAeval (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, AbcStatement.ht ((a : F) / b) - finrank ℚ F * logDiscr F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      varLocalHeight num ≤ AbcStatement.ht ((a : F) / b) + logDiscr F + Real.log (finrank ℚ F + q + 1) ∧
      varLocalHeight den ≤ AbcStatement.ht ((a : F) / b) + logDiscr F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * logDiscr F

def NumberFieldMvPolynomialCondition_108 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → rangeCoeff G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, varLocalHeight (G.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)

def NumberFieldMvPolynomialCondition_82 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, varLocalHeight (G.coeff i) ≤ B) → b ≠ 0 → rangeCoeff G a b ≠ 0 → ∃ R : NumberFieldNumDenBetaData F r, R.ValuationCondition q G a b B

def NumberFieldMvPolynomialCondition_46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : NumberFieldNumDenBetaData F r), R.ValuationCondition q G a b B →
    ∀ i, eval (R.encodeBound G K') (hNeBoundedDegree (𝓞 F) r K' (R.natDegreeIdentity G) R.integerInProof_8 R.corollariesInProof_36 R.integerInProof_9 i) = 0

def NumberFieldMvPolynomialCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : NumberFieldNumDenBetaData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.ValuationCondition q G a b B →
  (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
    (∀ i, varLocalHeight ((R.natDegreeIdentity G).coeff i) ≤ arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)) ∧
    r * intLogHeight R.integerInProof_8 ≤ arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    intLogHeight R.corollariesInProof_36 ≤ arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    intLogHeight R.integerInProof_9 ≤ arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    varLocalHeight (R.rangeCoeffRange G) ≤ arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    R.num ≠ 0 ∧ R.rangeCoeffRange G ≠ 0 ∧
    varLocalHeight R.num ≤ AbcStatement.ht ((a : F) / b) + arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    varLocalHeight R.den ≤ AbcStatement.ht ((a : F) / b) + arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    finrank ℚ F * (AbcStatement.ht ((a : F) / b) - arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)) ≤
      intLogHeight (Algebra.norm ℤ R.num)

def NumberFieldMvPolynomialCondition_128 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : NumberFieldNumDenBetaData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.ValuationCondition q G a b B →
  (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
    0 ≤ normFinrank (R.valueImpl G) / finrank ℚ F ∧
    normFinrank (R.valueImpl G) / finrank ℚ F ≤
      q * AbcStatement.ht ((a : F) / b) + arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) ∧
    varLocalHeight R.beta ≤ (q * AbcStatement.ht ((a : F) / b) - normFinrank (R.valueImpl G) / finrank ℚ F +
      arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)) / r ∧
    varLocalHeight (R.valueImpl G * R.zeta ^ r) ≤
      normFinrank (R.valueImpl G) / finrank ℚ F + arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)

def NumberFieldMvPolynomialCondition_119 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : NumberFieldNumDenBetaData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.ValuationCondition q G a b B →
  (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
    finrank ℚ F * (K' * (AbcStatement.ht ((a : F) / b) - arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)) +
      (1 - 2 / (r : ℝ)) * (normFinrank (R.valueImpl G) / finrank ℚ F) - heightOneSpectrumIntValuation q G a b -
      arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)) ≤ intLogHeight (Algebra.norm ℤ (R.num ^ K' * R.mvPolynomialInProof_4))

def NumberFieldMvPolynomialCondition_129 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : NumberFieldNumDenBetaData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.ValuationCondition q G a b B →
  (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
    ∀ x, varLocalHeight (R.encodeBound G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * AbcStatement.ht ((a : F) / b)

def ProCondition_5 : Prop :=
  NumberFieldInfinitePlaceCondition_21 → NumberFieldInfinitePlaceCondition_33 → NumberFieldMvPolynomialCondition_26 → MvPolynomialIsHomogeneousCondition_17 → NumberFieldMvPolynomialCondition_27 → MaxDerivationCondition → NumberFieldMvPolynomialCondition_143
def ArithmeticConditionCondition_30 : Prop := MvPolynomialIsHomogeneousCondition_21 → CharZeroMvPolynomialCondition_23 → NumberFieldPolynomialCondition_4 → NumberFieldMvPolynomialCondition_108
def ArithmeticConditionCondition_58 : Prop := NumberFieldMvPolynomialCondition_143 → NumberFieldMvPolynomialCondition_108 → MvPolynomialIsHomogeneousCondition_17 → MvPolynomialSquarefreeCondition → NumberFieldMvPolynomialCondition_19 → NumberFieldMvPolynomialCondition_28 →
  NumberFieldLogCondition_27 → NumberFieldMvPolynomialCondition_23 → ArithmeticCondition → NumberFieldLogCondition_8 → NumberFieldMvPolynomialCondition_82
def ArithmeticCondition_200 : Prop := NumberFieldMvPolynomialCondition_17 → MaxDerivationCondition → NumberFieldMvPolynomialCondition_128
def ArithmeticCondition_302 : Prop := MaxDerivationCondition → NumberFieldMvPolynomialCondition_119
def ArithmeticCondition_293 : Prop := NumberFieldMvPolynomialCondition_17 → MaxDerivationCondition → NumberFieldMvPolynomialCondition_129

end Arithmetic.BinaryForms
