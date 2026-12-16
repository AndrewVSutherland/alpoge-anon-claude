import P.DiophantineApplications.WronskianRatioBounds.SubStrictBound

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := coordinateWronskian D a i j / (a i * a j)

def AlgebraMapMvPolynomialCondition (D : Derivation K F F) (a : Fin 4 → F) (mvPolynomialInProof : K) (polynomialMvPolynomial : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = maxCoordinateValuation w a → w (a j) = maxCoordinateValuation w a →
    w (la D a i j / algebraMap K F mvPolynomialInProof - algebraMap K F (polynomialMvPolynomial j - polynomialMvPolynomial i)) < 1
end

def binaryPolynomialBinaryPolynomial_4.subgroupEquiv_4 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → FourTermEighthPowers.SubMatrixRelEqCases D b → FourTermEighthPowers.firstPairValuationRatio w b < 1 →
  (FourTermEighthPowers.firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 ≤ X → FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b ≤ X → FourTermEighthPowers.univSup_4 D w δ b < X →
  FourTermEighthPowers.scaledMinorValuationRatio D w δ b 2 ^ 2 < X ∧ FourTermEighthPowers.firstWronskianRatio D w b * maxWronskianRatio D w b < X

def binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a →
  FourTermEighthPowers.PostCarrier D w δ a ζ X → (∀ q, ¬ FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1) ∧ maxWronskianRatio D w a ^ 2 ≤ X

def binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a →
  FourTermEighthPowers.PostCarrier D w δ a ζ X → (∀ i, w (a i) = maxCoordinateValuation w a) →
  FourTermEighthPowers.maxScaledMinorRatio D w δ a ≤ maxWronskianRatio D w a ∧ maxWronskianRatio D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def binaryPolynomialBinaryPolynomial_4.ValuationCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, primrecSucc (S.w d g) = 0

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_3 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (mvPolynomialInProof : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a → FourTermEighthPowers.PlaceMaxCondition K a → InfDetFinDimData K S.finsuppStrictBound → Nonempty S.Dir →
  (∀ d, FourTermEighthPowers.PostCarrier D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.finsuppStrictBound (algebraMap K F mvPolynomialInProof) ^ 2 = X →
  ∃ polynomialMvPolynomial : Fin 4 → K, polynomialMvPolynomial 3 = 0 ∧ polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 ∧ (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) ∧
    AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial S.finsuppStrictBound ∧ ∀ d, AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial (S.w d)

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_4 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (mvPolynomialInProof : K)
  (polynomialMvPolynomial : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → FourTermEighthPowers.SubMatrixRelEqCases D a → FourTermEighthPowers.PlaceMaxCondition K a → InfDetFinDimData K S.finsuppStrictBound →
  Nonempty S.Dir → (∀ d, FourTermEighthPowers.PostCarrier D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.finsuppStrictBound (algebraMap K F mvPolynomialInProof) ^ 2 = X → polynomialMvPolynomial 3 = 0 → polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 → (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) →
  AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial S.finsuppStrictBound → (∀ d, AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial (S.w d)) →
  (∃ w ∈ valuationInProof K (a 1 / a 3), S.finsuppStrictBound.IsEquiv w) →
  ‖polynomialMvPolynomial 1‖ = 1 ∧ (∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) ∧
  (∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j / a 3 ^ 2) ≤ S.finsuppStrictBound (algebraMap K F (mvPolynomialInProof * polynomialMvPolynomial 1))) ∧
  S.finsuppStrictBound (coordinateWronskian D a 2 0 / (a 3 ^ 2 * algebraMap K F (mvPolynomialInProof * polynomialMvPolynomial 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = polynomialMvPolynomial 2 / polynomialMvPolynomial 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.finsuppStrictBound (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.finsuppStrictBound (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end Arithmetic.TwoAdicEighthPowers
