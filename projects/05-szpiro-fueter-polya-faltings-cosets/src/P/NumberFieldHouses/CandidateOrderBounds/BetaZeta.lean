import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.F
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def mvPolynomialDvdAeval {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def arithmeticInProof_8 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + arithmeticAbelianHeights_7 d

structure NumberFieldNumDenBetaData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  integerInProof_8 : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  corollariesInProof_36 : ℤ
  sumMemSubmodule_2 : 𝓞 F
  inlInr_9 : 𝓞 F
  inlInr_12 : 𝓞 F
  integerInProof_9 : ℤ
  rangeInProof_26 : 𝓞 F
  polynomialInProof_61 : Polynomial (𝓞 F)
  polynomialInProof_57 : Polynomial (𝓞 F)

namespace NumberFieldNumDenBetaData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def natDegreeIdentity (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := mvPolynomialDvdAeval (R.shift : 𝓞 F) G

def valueImpl (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := rangeCoeff (R.natDegreeIdentity G) R.num R.den

def mvPolynomialInProof_4 (R : NumberFieldNumDenBetaData F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure ValuationCondition (R : NumberFieldNumDenBetaData F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  specIdentity_10 : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  isOpenMemTarget : R.zeta * R.beta = R.integerInProof_8
  split : (R.corollariesInProof_36 : 𝓞 F) * R.valueImpl G = (∏ j, R.part j ^ ex r j) * R.sumMemSubmodule_2
  normIdentity_2 : R.inlInr_9 * R.num + R.inlInr_12 * R.den = R.integerInProof_9
  metricStrictBound : R.polynomialInProof_61 * polynomialInProof_7 (R.natDegreeIdentity G) + R.polynomialInProof_57 * Polynomial.derivative (polynomialInProof_7 (R.natDegreeIdentity G)) =
    Polynomial.C R.rangeInProof_26
  denNeZero : R.den ≠ 0
  iffBasicOpen : R.valueImpl G ≠ 0
  hRangeDistinct : R.integerInProof_8 ≠ 0 ∧ R.corollariesInProof_36 ≠ 0 ∧ R.integerInProof_9 ≠ 0 ∧ R.rangeInProof_26 ≠ 0
  coeffNeZero_4 : rangeCoeff (R.natDegreeIdentity G) 0 1 ≠ 0
  evalDistinct_2 : (R.natDegreeIdentity G).IsHomogeneous q
  coeff : ∀ i, varLocalHeight ((R.natDegreeIdentity G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  hRangeBound : varLocalHeight R.rangeInProof_26 ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  infinitePlaceAbcStatement : ∀ w : InfinitePlace F, AbcStatement.ht ((a : F) / b) - Module.finrank ℚ F * logDiscr F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  hNumLeAbcStatement : varLocalHeight R.num ≤ AbcStatement.ht ((a : F) / b) + logDiscr F + Real.log (Module.finrank ℚ F + q + 1)
  hDenLeAbcStatement : varLocalHeight R.den ≤ AbcStatement.ht ((a : F) / b) + logDiscr F
  hLogLeFinrank : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * logDiscr F
  algebraMapInProof_17 : Real.log |(R.integerInProof_8 : ℝ)| ≤ Module.finrank ℚ F * logDiscr F
  hValueLeNormFinrank : varLocalHeight (R.valueImpl G * R.zeta ^ r) ≤ normFinrank (R.valueImpl G) / Module.finrank ℚ F + r * logDiscr F
  hBetaLeValue : varLocalHeight R.beta ≤ (varLocalHeight (R.valueImpl G) - normFinrank (R.valueImpl G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * logDiscr F
  hLogLeFinrank_2 : Real.log |(R.corollariesInProof_36 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * logDiscr F
  finiteIndexInProof_7 : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    varLocalHeight (∏ j, R.part j ^ k j) ≤ varLocalHeight (R.valueImpl G) + (r : ℝ) ^ 4 * logDiscr F
  hNormFinrankBound : (1 - 2 / (r : ℝ)) * normFinrank (R.valueImpl G) - uniqueFactorizationMonoidInProof (Ideal.span {R.valueImpl G}) ≤ normFinrank R.mvPolynomialInProof_4
  radical : uniqueFactorizationMonoidInProof (Ideal.span {R.valueImpl G}) ≤
    Module.finrank ℚ F * heightOneSpectrumIntValuation q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  hLogBound_24 : Real.log |(R.integerInProof_9 : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + arithmeticAbelianHeights_7 (Module.finrank ℚ F) * logDiscr F
  hInlInrLeFinrank : varLocalHeight R.inlInr_9 ≤ Module.finrank ℚ F * varLocalHeight R.den + arithmeticAbelianHeights_7 (Module.finrank ℚ F) * logDiscr F

def encodeBound (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : IhCases r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.valueImpl G * R.zeta ^ r, R.zeta, R.sumMemSubmodule_2, R.num ^ K' * R.mvPolynomialInProof_4, R.inlInr_9,
    R.inlInr_12] R.part

def rangeCoeffRange (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := rangeCoeff (R.natDegreeIdentity G) 0 1 * R.rangeInProof_26

end NumberFieldNumDenBetaData

end Arithmetic.BinaryForms
