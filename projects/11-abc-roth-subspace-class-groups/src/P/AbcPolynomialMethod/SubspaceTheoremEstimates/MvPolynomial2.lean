import P.AbcPolynomialMethod.NumberFieldAbcTriples.InrInl

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def mvPolynomialInProof_257 (G : ℕ) (f : Fin q) : MvPolynomial (InrCarrier N q d) R := ∏ i : Fin N, X (InrCarrier.u f i) ^ G

def mvPolynomialInProof_254 (G : ℕ) (f : Fin q) : MvPolynomial (InrCarrier N q d) R := ∏ f' ∈ Finset.univ.erase f, mvPolynomialInProof_257 R G f'

def mvPolynomialInProof_155 (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ)
    (j₁ j₂ : Fin N)
    (e G subgroupInProof_8 r : ℕ) : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R
  | .inl (ρ, i, b) => X (InrCarrier.n ρ i b) - X (InrCarrier.epImpl ρ) * mvPolynomialInProof_107 R B (finiteIndexInProof_15 ρ) i b
  | .inr (.inl ρ) => X (InrCarrier.n' ρ) - X (InrCarrier.epImpl ρ) * X InrCarrier.polynomialMvPolynomial
  | .inr (.inr (.inl k)) =>
    ![X InrCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrier.epImpl ρ)) ^ e * X InrCarrier.polynomialMvPolynomial,
      X InrCarrier.existsMatrixTrace - X InrCarrier.maxLeRange * ∏ f : Fin q, mvPolynomialInProof_257 R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * mvPolynomialInProof_107 R B f i b - X (InrCarrier.u f i) ^ r * X
      (InrCarrier.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (InrCarrier.A f) * mvPolynomialInProof_254 R G f) - C (M : R) ^ subgroupInProof_8,
      C (M₀ : R) * mvPolynomialInProof_141 R j₁ - X InrCarrier.g * X InrCarrier.a,
      C (M₀ : R) * (mvPolynomialInProof_141 R j₂ + C (jjImpl : R) * mvPolynomialInProof_141 R j₁) - X InrCarrier.g * X InrCarrier.comapIdentity,
      X InrCarrier.submoduleInProof_50 * X InrCarrier.a + X InrCarrier.tendstoAtTop * X InrCarrier.comapIdentity - C (M₀ : R)] k

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
