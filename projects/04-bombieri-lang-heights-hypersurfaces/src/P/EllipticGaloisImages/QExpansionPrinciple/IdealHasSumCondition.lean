module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def IdealHasSumCondition_2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra A ℂ] (I : Ideal A) (N a : ℕ) (c : ℕ → A) (f : ℍ → ℂ),
    0 < N → (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) → (∀ n, c n ∈ I) →
    (∀ τ : ℍ, HasSum (fun n => algebraMap A ℂ (c n) * qParam N τ ^ n) (qParam N τ ^ a * f τ)) →
    ∃ P : Polynomial A, P.natDegree ≤ a / N ∧ (∀ n, P.coeff n ∈ I) ∧
      ∀ τ, f τ = Polynomial.aeval (modularFormDiscriminant τ) P

def IdealEquivCondition : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra A ℂ] (I : Ideal A) (ι : Type) [Fintype ι] (F : ι → ℍ → ℂ)
    (N b : ℕ) (c : ι → ℕ → A), 0 < N →
    (∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι, ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ) →
    (∀ i n, c i n ∈ I) →
    (∀ i (τ : ℍ), HasSum (fun n => algebraMap A ℂ (c i n) * qParam N τ ^ n)
      (qParam N τ ^ b * F i τ)) →
    ∀ k : ℕ, ∃ P : Polynomial A, P.natDegree ≤ k * b / N ∧ (∀ n, P.coeff n ∈ I ^ k) ∧
      ∀ τ, (Finset.univ.val.map fun i => F i τ).esymm k = Polynomial.aeval (modularFormDiscriminant τ) P

def IdealHasSumCondition : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra A ℂ] (I : Ideal A) (N a b : ℕ) (c : ℕ → ℕ → A)
    (f : ℍ → ℍ → ℂ), 0 < N → (∀ (γ : SL(2, ℤ)) τ σ, f (γ • τ) σ = f τ σ) →
    (∀ (γ : SL(2, ℤ)) τ σ, f τ (γ • σ) = f τ σ) → (∀ m n, c m n ∈ I) →
    (∀ τ σ : ℍ, HasSum (fun q : ℕ × ℕ => algebraMap A ℂ (c q.1 q.2) * qParam N τ ^ q.1 *
      qParam N σ ^ q.2) (qParam N τ ^ a * qParam N σ ^ b * f τ σ)) →
    ∃ P : MvPolynomial (Fin 2) A, P.degreeOf 0 ≤ a / N ∧ P.degreeOf 1 ≤ b / N ∧
      (∀ s, P.coeff s ∈ I) ∧ ∀ τ σ, f τ σ = MvPolynomial.aeval ![modularFormDiscriminant τ, modularFormDiscriminant σ] P

end Corollaries
