module
public import Mathlib

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

def InjectiveAlgebraMapCondition_3 : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] [Algebra S R], Function.Injective (algebraMap S R) →
    Algebra.IsIntegral S R → ringKrullDim R = ringKrullDim S

def MvPolynomialIsUnitCondition : Prop :=
  ∀ (k : Type) [Field k] (d : ℕ) (h : MvPolynomial (Fin d) k), h ≠ 0 → ¬ IsUnit h →
    ringKrullDim (MvPolynomial (Fin d) k ⧸ Ideal.span {h}) + 1 = d

def IsDomainFiniteTypeCondition_14 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ∃ d : ℕ, ringKrullDim A = d ∧
      ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ringKrullDim (A ⧸ Q) + 1 = d

def ArithmeticAbelianHeightsCondition_144 : Prop :=
  MvPolynomialIsUnitCondition → InjectiveAlgebraMapCondition_3 → IsDomainFiniteTypeCondition_14

def IsDomainFiniteTypeCondition_4 : Prop :=
  ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra S R] [Algebra.IsIntegral S R] (I : Ideal S),
    Function.Injective (algebraMap S R) → I ≠ ⊥ → ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S →
    ∀ Q : Ideal R, Q.IsPrime → I.map (algebraMap S R) ≤ Q → 2 ≤ Q.height

def ArithmeticAbelianHeightsCondition_194 : Prop :=
  IsDomainFiniteTypeCondition_14 → InjectiveAlgebraMapCondition_3 → IsDomainFiniteTypeCondition_4

end Arithmetic.AbelianHeights.SubringCarrier
