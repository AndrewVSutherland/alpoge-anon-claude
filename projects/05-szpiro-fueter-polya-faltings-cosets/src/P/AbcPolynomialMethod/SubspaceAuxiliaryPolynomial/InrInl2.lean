module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.InrInl

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open MvPolynomial

abbrev InrCarrier_2 (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev InrCarrierCarrier (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ InrCarrier_2 N q r₁ ⊕
    (InrCarrier_2 N q r₁ × Fin N × Fin (N - 1)) ⊕ InrCarrier_2 N q r₁ ⊕ Fin 8

namespace InrCarrierCarrier
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : InrCarrierCarrier N q d r₁ := .inl (b, i)
abbrev epImpl (ρ : Fin d) : InrCarrierCarrier N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : InrCarrier_2 N q r₁) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : InrCarrier_2 N q r₁) (i : Fin N) (b : Fin (N - 1)) : InrCarrierCarrier N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : InrCarrier_2 N q r₁) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev ackMembership (k : Fin 8) : InrCarrierCarrier N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev polynomialMvPolynomial : InrCarrierCarrier N q d r₁ := ackMembership 0
abbrev maxLeRange : InrCarrierCarrier N q d r₁ := ackMembership 1
abbrev existsMatrixTrace : InrCarrierCarrier N q d r₁ := ackMembership 2
abbrev a : InrCarrierCarrier N q d r₁ := ackMembership 3
abbrev comapIdentity : InrCarrierCarrier N q d r₁ := ackMembership 4
abbrev g : InrCarrierCarrier N q d r₁ := ackMembership 5
abbrev submoduleInProof_50 : InrCarrierCarrier N q d r₁ := ackMembership 6
abbrev tendstoAtTop : InrCarrierCarrier N q d r₁ := ackMembership 7
end InrCarrierCarrier

abbrev InrCarrierCarrier_2 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (InrCarrier_2 N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def mvPolynomialInProof_111 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (InrCarrierCarrier N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (InrCarrierCarrier.y b j)

def mvPolynomialInProof_134 (j : Fin N) : MvPolynomial (InrCarrierCarrier N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (InrCarrierCarrier.y b (inrCarrier j i)) : MvPolynomial (InrCarrierCarrier N q d r₁) R))

def mvPolynomialInProof_131 (G : InrCarrier_2 N q r₁ → ℕ) (g : InrCarrier_2 N q r₁) : MvPolynomial (InrCarrierCarrier N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (InrCarrierCarrier.u g') ^ G g'

def mvPolynomialInProof_65 (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : InrCarrier_2 N q r₁ → ℕ) (subgroupInProof_8 : ℕ) : InrCarrierCarrier_2 N q d r₁ → MvPolynomial (InrCarrierCarrier N q d r₁) R
  | .inl (ρ, i, b) => X (InrCarrierCarrier.n ρ i b) - X (InrCarrierCarrier.epImpl ρ) * mvPolynomialInProof_111 R B (finiteIndexInProof_15 ρ) i b
  | .inr (.inl ρ) => X (InrCarrierCarrier.n' ρ) - X (InrCarrierCarrier.epImpl ρ) * X InrCarrierCarrier.polynomialMvPolynomial
  | .inr (.inr (.inl k)) =>
    ![X InrCarrierCarrier.maxLeRange - (∑ ρ : Fin d, X (InrCarrierCarrier.epImpl ρ)) ^ e * X InrCarrierCarrier.polynomialMvPolynomial,
      X InrCarrierCarrier.existsMatrixTrace - X InrCarrierCarrier.maxLeRange * ∏ g : InrCarrier_2 N q r₁, X (InrCarrierCarrier.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * mvPolynomialInProof_111 R B g.1 i b - X (InrCarrierCarrier.u g) ^ (g.2 i : ℕ) * X (InrCarrierCarrier.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : InrCarrier_2 N q r₁, X (InrCarrierCarrier.A g) * mvPolynomialInProof_131 R G g) - C (M : R) ^ subgroupInProof_8,
      C (M₀ : R) * mvPolynomialInProof_134 R j₁ - X InrCarrierCarrier.g * X InrCarrierCarrier.a,
      C (M₀ : R) * (mvPolynomialInProof_134 R j₂ + C (jjImpl : R) * mvPolynomialInProof_134 R j₁) - X InrCarrierCarrier.g * X InrCarrierCarrier.comapIdentity,
      X InrCarrierCarrier.submoduleInProof_50 * X InrCarrierCarrier.a + X InrCarrierCarrier.tendstoAtTop * X InrCarrierCarrier.comapIdentity - C (M₀ : R)] k
end

def comapIdentity_9 {N q d r₁ : ℕ} : ℕ → InrCarrierCarrier N q d r₁
  | 0 => InrCarrierCarrier.existsMatrixTrace
  | _ + 1 => InrCarrierCarrier.comapIdentity

end Arithmetic.Roth.Subspace
