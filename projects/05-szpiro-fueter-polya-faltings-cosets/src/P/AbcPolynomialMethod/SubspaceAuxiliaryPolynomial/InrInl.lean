module
public import P.EffectiveHeightBounds.KappaConstants.NumberFieldFinrankCondition
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open MvPolynomial

abbrev InrCarrier (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace InrCarrier
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : InrCarrier N q d := .inl (b, i)
abbrev epImpl (ρ : Fin d) : InrCarrier N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : InrCarrier N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : InrCarrier N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inr (.inl (f, i, b))))))
abbrev A (f : Fin q) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev ackMembership (k : Fin 8) : InrCarrier N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev polynomialMvPolynomial : InrCarrier N q d := ackMembership 0
abbrev maxLeRange : InrCarrier N q d := ackMembership 1
abbrev existsMatrixTrace : InrCarrier N q d := ackMembership 2
abbrev a : InrCarrier N q d := ackMembership 3
abbrev comapIdentity : InrCarrier N q d := ackMembership 4
abbrev g : InrCarrier N q d := ackMembership 5
abbrev submoduleInProof_50 : InrCarrier N q d := ackMembership 6
abbrev tendstoAtTop : InrCarrier N q d := ackMembership 7
end InrCarrier

abbrev InrCarrierCarrier_3 (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def inrCarrier {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def mvPolynomialInProof_107 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (InrCarrier N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (InrCarrier.y b j)

def mvPolynomialInProof_141 (j : Fin N) : MvPolynomial (InrCarrier N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (InrCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrier N q d) R))

def mvPolynomialInProof_57 (f : Fin q) : MvPolynomial (InrCarrier N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (InrCarrier.u f' i)

def mvPolynomialInProof_194 (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (e G r : ℕ) : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R
  | .inl (ρ, i, b) => X (InrCarrier.n ρ i b) - X (InrCarrier.epImpl ρ) * mvPolynomialInProof_107 R B (finiteIndexInProof_15 ρ) i b
  | .inr (.inl ρ) => X (InrCarrier.n' ρ) - X (InrCarrier.epImpl ρ) * X InrCarrier.polynomialMvPolynomial
  | .inr (.inr (.inl k)) =>
    ![X InrCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrier.epImpl ρ)) ^ e * X InrCarrier.polynomialMvPolynomial,
      X InrCarrier.existsMatrixTrace - X InrCarrier.maxLeRange * ∏ f : Fin q, ∏ i : Fin N, X (InrCarrier.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * mvPolynomialInProof_107 R B f i b - X (InrCarrier.u f i) ^ r * X (InrCarrier.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (InrCarrier.A f) * mvPolynomialInProof_57 R f) - C (M : R),
      C (M₀ : R) * mvPolynomialInProof_141 R j₁ - X InrCarrier.g * X InrCarrier.a,
      C (M₀ : R) * (mvPolynomialInProof_141 R j₂ + C (jjImpl : R) * mvPolynomialInProof_141 R j₁) - X InrCarrier.g * X InrCarrier.comapIdentity,
      X InrCarrier.submoduleInProof_50 * X InrCarrier.a + X InrCarrier.tendstoAtTop * X InrCarrier.comapIdentity - C (M₀ : R)] k
end

def comapIdentity_10 {N q d : ℕ} : ℕ → InrCarrier N q d
  | 0 => InrCarrier.existsMatrixTrace
  | _ + 1 => InrCarrier.comapIdentity

end Arithmetic.Roth.Subspace
