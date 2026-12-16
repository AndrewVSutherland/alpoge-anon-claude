module
public import P.DiophantineApplications.CurveFunctionFields.ValuationSubring
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField

def CharZeroTranscendentalCondition_11 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, AlgebraMapCondition_8 k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, ValuationCondition_13 K O π

def CharZeroTranscendentalCondition_7 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), AlgebraMapCondition_8 k K O →
    ValuationCondition_13 K O π → ∀ u ∈ O, mvPolynomialInProof_99 k K π u ∈ O

def CharZeroTranscendentalCondition_4 : Prop := CharZeroTranscendentalCondition_7 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), AlgebraMapCondition_8 k K O →
    ValuationCondition_13 K O π → ∀ s : K,
      SubmoduleSpanCondition_27 k K O (s • KaehlerDifferential.D k K t) ↔ s / mvPolynomialInProof_99 k K t π ∈ O

def CharZeroValuationSubringCondition_15 : Prop := CharZeroTranscendentalCondition_7 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → ArithmeticHeightTransferCondition k K t P O → ValuationCondition_13 K O π →
      mvPolynomialInProof_99 k K t π * aeval t P / π ∈ O ∧ π / (mvPolynomialInProof_99 k K t π * aeval t P) ∈ O

def IsDomainIsDedekindDomainCondition : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def CharZeroTranscendentalCondition_20 : Prop := IsDomainIsDedekindDomainCondition → CharZeroTranscendentalCondition_11 → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ valuationSubringInProof_41 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, ArithmeticHeightTransferCondition k K t P O → ∀ π : K, ValuationCondition_13 K O π → s * aeval t P / π ∈ O

def CharZeroTranscendentalCondition_25 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, ArithmeticHeightTransferCondition k K t P O → SubmoduleSpanCondition_27 k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ valuationSubringInProof_41 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def ArithmeticCondition_539 : Prop := CharZeroTranscendentalCondition_11 → CharZeroTranscendentalCondition_7 → CharZeroTranscendentalCondition_4 → CharZeroValuationSubringCondition_15 →
  IsDomainIsDedekindDomainCondition → CharZeroTranscendentalCondition_20 → CharZeroTranscendentalCondition_25

end Arithmetic.CurveFunctionFields
