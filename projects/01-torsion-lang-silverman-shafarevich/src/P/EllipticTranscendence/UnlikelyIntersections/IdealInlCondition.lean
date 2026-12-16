import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections

noncomputable section

open MvPolynomial

abbrev MvPolynomialAlgebraicNumbersCarrier (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl

def mvPolynomialAeval_5 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def inrInProof_25 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ mvPolynomialAeval_5 p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def algebraicNumbersMvPolynomial {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (Q v)}

def inlInProof_26 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def inrInProof_13 {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def IsPrimeRingKrullDimCondition {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (MvPolynomialAlgebraicNumbersCarrier n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def IsCMInlCondition {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), JInvariantUnlikelyIntersections.IsCMImpl c → ∃ P ∈ algebraicNumbersMvPolynomial p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ algebraicNumbersMvPolynomial p, ¬ JInvariantUnlikelyIntersections.DiscriminantCondition N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ algebraicNumbersMvPolynomial p, inrInProof_13 a P ≠ 1

def InrCondition_3 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ algebraicNumbersMvPolynomial p, inrInProof_13 a P = c

def inlInProof_42 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ mvPolynomialAeval_5 p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    JInvariantUnlikelyIntersections.IsCMCondition_2 (inlInProof_26 P) i i' ∧ JInvariantUnlikelyIntersections.IsCMCondition_2 (inlInProof_26 P) i₂ i₂'}

def inrInl_46 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ inrInProof_25 p ∧ (∃ i i' : Fin n, JInvariantUnlikelyIntersections.IsCMCondition_2 (inlInProof_26 P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ inrInProof_13 a P = 1}

def inrLinearIndependent {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ inrInProof_25 p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    inrInProof_13 a P = 1 ∧ inrInProof_13 a' P = 1}

def subalgebraInProof_6 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → IsCMInlCondition p → (inlInProof_42 p).Finite

def IdealInrInlCondition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → IsCMInlCondition p → (inrInl_46 p).Finite

def subgroupEquiv : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ algebraicNumbersMvPolynomial p, inrInProof_13 a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ InrCondition_3 p a) → (inrLinearIndependent p).Finite

def IdealInrCondition : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ algebraicNumbersMvPolynomial p, inrInProof_13 a P ≠ 1) → (inrLinearIndependent p).Finite

def IdealInlCondition_4 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n k : ℕ) (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)), IsPrimeRingKrullDimCondition p → IsCMInlCondition p → (inrLinearIndependent p).Finite →
      (inlInProof_42 p ∪ inrInl_46 p ∪ inrLinearIndependent p).Finite

end

end UnlikelyIntersections
