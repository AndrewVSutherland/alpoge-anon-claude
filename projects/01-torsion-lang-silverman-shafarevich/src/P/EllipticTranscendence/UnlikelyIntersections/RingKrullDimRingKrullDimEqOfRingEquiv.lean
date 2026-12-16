import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections

open UpperHalfPlane ModularForm

noncomputable section

abbrev AlgebraicNumbersImpl : Type := algebraicClosure ℚ ℂ

def discriminantInProof (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def DiscriminantCondition (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = discriminantInProof τ ∧ y = discriminantInProof τ'

def IsCMImpl (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = discriminantInProof τ

def IsCMCondition_2 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCMImpl (x i) else ∃ N : ℕ, DiscriminantCondition N (x i) (x k)

def mvPolynomialEval_8 {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def mvPolynomialAeval_3 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def IsCMAlgebraMapCondition_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), IsCMImpl c → ∃ x ∈ mvPolynomialEval_8 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ mvPolynomialEval_8 p, ¬ DiscriminantCondition N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def subringMvPolynomial_4 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → IsCMAlgebraMapCondition_2 p →
        {x | x ∈ mvPolynomialAeval_3 p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ IsCMCondition_2 x i k ∧ IsCMCondition_2 x i' k'}.Finite

def IsAlgClosedIdealCondition_4 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ mvPolynomialAeval_3 p ∧ ∀ i : Fin n, IsCMImpl (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ mvPolynomialAeval_3 p, ∃ y ∈ mvPolynomialAeval_3 p, x i ≠ y i) → (∃ x ∈ mvPolynomialAeval_3 p, ∃ y ∈ mvPolynomialAeval_3 p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ mvPolynomialAeval_3 p, DiscriminantCondition N (x i) (x k)

theorem discriminantEqPow (τ : ℍ) : discriminantInProof τ * discriminant τ = E₄ τ ^ 3 := by
  unfold discriminantInProof
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem isCMDiscriminant : IsCMImpl (discriminantInProof UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem discriminantInProof_4 (τ : ℍ) : DiscriminantCondition 1 (discriminantInProof τ) (discriminantInProof τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem notImPosUpperHalfPlane (x y : ℂ) : ¬ DiscriminantCondition 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem idealIdentity_124 (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        IsCMAlgebraMapCondition_2 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ mvPolynomialEval_8 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end JInvariantUnlikelyIntersections
