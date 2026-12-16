module
public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

structure NormedAddCommGroupInnerProduct_4 (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  hTotalDegreeLeC : ∀ i, (ρ i).totalDegree ≤ c
  hTotalDegreeLeC_2 : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  hAevalMembership : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace NormedAddCommGroupInnerProduct_4
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : NormedAddCommGroupInnerProduct_4 ι κ c p) (K : Type) [Field K]

def shift : MatrixCoeffCarrier K 2 ι →ₐ[K] MatrixCoeffCarrier K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  aevalIdentity p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((wittVector_20 p K (S.η l)).coeff 0)

def polynomialInProof_22 : Pt p (ι ⊕ Option κ) (Polynomial (Polynomial (MatrixCoeffCarrier K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (aevalIdentity p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((wittVector_20 p K (S.ρ i)).coeff 0)))

def posBound (A : MatrixCoeffCarrier K 2 ι) : MatrixCoeffCarrier K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((wittVector_20 p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.polynomialInProof_22 K) (S.shift K A)).coeff j))

def idealInProof_28 : Ideal (MatrixCoeffCarrier K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (wittVector_20 p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(wittVector_20 p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end NormedAddCommGroupInnerProduct_4

def PrimeCharPCondition_177 (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : NormedAddCommGroupInnerProduct_4 ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : NormedAddCommGroupInnerProduct_4 ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def SubmoduleDepShiftCondition : Prop := PrimeCharPCondition_177 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ submoduleDep p _ K τ γ,
    S.shift K A ∈ submoduleDep p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def PrimeCharPCondition_129 : Prop := PrimeCharPCondition_177 fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ submoduleDep p _ K τ γ, S.posBound K A ∈ submoduleDep p _ K τ (γ + 4 * c * t₀)

def IsLinearMapPosBoundCondition : Prop := PrimeCharPCondition_177 fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.posBound K) ∧
  ∀ h A, S.posBound K (mvPolynomialSubfield p K h * A) = mvPolynomialSubfield p K h * S.posBound K A

def RangePosBoundCondition : Prop := PrimeCharPCondition_177 fun ι _ _ _ _ p _ S K _ => ∀ x : Pt p ι K,
  AevalConditionAevalCondition (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.posBound K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def ShiftCoeffCondition : Prop := PrimeCharPCondition_177 fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((wittVector_20 p K (S.ρ i)).coeff j) - (wittVector_20 (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(wittVector_20 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.idealInProof_28 K

def CoeffPosBoundCondition : Prop := PrimeCharPCondition_177 fun _ _ _ _ c p _ S K _ => p ≠ 2 → (wittVector_20 p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ submoduleInProof_247 p K S.ρ b, S.posBound K A ∈ submoduleSubfield_9 p K S.ρ (b + (9 * c + 2))

def ArithmeticSubmoduleMatrixCondition_6 : Prop := PrimeCharPCondition_42 → SubmoduleDepShiftCondition → PrimeCharPCondition_129
def FactsCondition_2 : Prop := PrimeCharPCondition_42 → SubmoduleDepShiftCondition → RangePosBoundCondition
def FactsCondition : Prop := PrimeCharPCondition_42 → SubmoduleDepShiftCondition → ShiftCoeffCondition → IsLinearMapPosBoundCondition → PrimeCharPCondition_129 →
  CoeffPosBoundCondition

theorem factsMk (weight : SubmoduleDepShiftCondition) (grpOverPrimes_2 : IsLinearMapPosBoundCondition) (relations : ShiftCoeffCondition)
    (degree : ArithmeticSubmoduleMatrixCondition_6) (value : FactsCondition_2) (hValueEqZero_4 : FactsCondition) : LiftLiftConditionCondition_6 := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : NormedAddCommGroupInnerProduct_4 ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(grpOverPrimes_2 ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (grpOverPrimes_2 ι κ c p S K).2,
    value facts weight ι κ c p S K, hValueEqZero_4 facts weight relations grpOverPrimes_2 (degree facts weight) ι κ c p S K hp h₀⟩
  refine depIffSupport.2 fun a ha => (depIffSupport.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end Arithmetic.CurveReduction.EffectiveFormImpl
