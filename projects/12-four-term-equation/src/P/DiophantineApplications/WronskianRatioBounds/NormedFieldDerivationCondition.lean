import P.DiophantineApplications.WronskianRatioBounds.BinaryPolynomial2

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def algebraMapMvPolynomial_3 (D : Derivation K F F) (b : Fin 4 → F) (mvPolynomialInProof : K) (i j : Fin 4) : F :=
  coordinateWronskian D b j i / (b i * b j * algebraMap K F mvPolynomialInProof)

def MaxMvPolynomialCondition (D : Derivation K F F) (b : Fin 4 → F) (mvPolynomialInProof c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMap K F c) < 1

def EdgeAlgebraMapCondition {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → PairSpaceCondition D → IsCurveFunctionField K F → FourTermEighthPowers.SubMatrixRelEqCases D a → FourTermEighthPowers.PlaceMaxCondition K a →
  FourTermEighthPowers.algebraMapIdentity D a ⊆ B → Core C → (∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) → FourTermEighthPowers.ValuationSubmonoidCondition → FourTermEighthPowers.Choice → FourTermEighthPowers.ForAllDataValCondition →
  (∀ x, FourTermEighthPowers.Flat (C.S x) (FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a) X ∧
    FourTermEighthPowers.EtaleCoordinatesCondition_4 (C.S x) (FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).finsuppStrictBound 2 * L ^ 2 ≤ X) →
  AtTopHQCondition K fun j => FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a j / FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 3

def binaryPolynomialBinaryPolynomial_4.SupportMonomialCondition : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition_2 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (mvPolynomialInProof c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → EdgeAlgebraMapCondition C → (∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) →
  (∀ δ i j, algebraMapMvPolynomial_3 D b mvPolynomialInProof i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  MaxMvPolynomialCondition D b mvPolynomialInProof c ((C.S e.1).w e.2) → MaxMvPolynomialCondition D b mvPolynomialInProof c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (mvPolynomialInProof : K) (polynomialMvPolynomial padicValNatInProof : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → EdgeAlgebraMapCondition C → (∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) →
  (∀ δ i j, la D a i j / algebraMap K F mvPolynomialInProof ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖polynomialMvPolynomial i‖ ≤ 1) → (∀ i, ‖padicValNatInProof i‖ ≤ 1) → polynomialMvPolynomial 3 = 0 → padicValNatInProof 3 = 0 → polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 → padicValNatInProof 0 = padicValNatInProof 1 + padicValNatInProof 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    maxCoordinateValuation ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  AlgebraMapMvPolynomialCondition D a mvPolynomialInProof polynomialMvPolynomial ((C.S e.1).w e.2) → AlgebraMapMvPolynomialCondition D a mvPolynomialInProof padicValNatInProof ((C.S e'.1).w e'.2) → ∀ i, ‖polynomialMvPolynomial i - padicValNatInProof i‖ < 1

end Arithmetic.TwoAdicEighthPowers
