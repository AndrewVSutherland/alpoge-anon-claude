import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.UnlikelyIntersections.IteratedTower

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial

noncomputable section

variable {n : ℕ}

def MvPolynomialEvalCondition_9 (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def MvPolynomialEvalCondition_10 (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = trdegMvPolynomial q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def CardCondition_61 (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, DiscriminantCondition N (x a) (x i)

def sInfCardCondition (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | CardCondition_61 (mvPolynomialAeval_3 q) r} : ℕ) : ℤ) - (trdegMvPolynomial q : ℤ)

def NcardUnivCondition (differentiableOnGtEval : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → differentiableOnGtEval q < differentiableOnGtEval q'

def ex (n : ℕ) : ℕ := iteratedTower 3 (n + 8)

def IdealMvPolynomialCondition_13 : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → MvPolynomialEvalCondition_9 Set.univ δ p → NcardUnivCondition sInfCardCondition p q →
    MvPolynomialEvalCondition_10 Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvPolynomialAeval_3 q, ∃ y ∈ mvPolynomialAeval_3 q, x i ≠ y i) →
      (∀ x ∈ mvPolynomialAeval_3 q, DiscriminantCondition N (x i) (x k)) → N ≤ δ ^ ex n

def submoduleInProof (n δ A B D : ℕ) : ℕ := iteratedTower ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def FormsNcardCondition (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | NcardUnivCondition polynomialMvPolynomial_2 p q}.Finite ∧ {q | NcardUnivCondition polynomialMvPolynomial_2 p q}.ncard ≤ ω ∧ ∀ q, NcardUnivCondition polynomialMvPolynomial_2 p q → MvPolynomialEvalCondition_10 K ω q ∧
    (∀ i c, IsCMImpl c → (∀ x ∈ mvPolynomialAeval_3 q, x i = c) → DiscriminantCondition_3 ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvPolynomialAeval_3 q, ¬ IsCMImpl (x i)) → (∀ x ∈ mvPolynomialAeval_3 q, DiscriminantCondition N (x i) (x k)) → N ≤ ω

def IntermediateFieldIntermediateField : Prop :=
  ∀ A B : ℕ, 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ → Module.finrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀ ≤ D →
      MvPolynomialEvalCondition_9 K₀ δ p → FormsNcardCondition K₀ (submoduleInProof n δ A B D) p

end

end ModularOptimalSubvarieties
