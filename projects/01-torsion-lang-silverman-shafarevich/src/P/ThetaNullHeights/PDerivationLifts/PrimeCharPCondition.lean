module
public import P.ThetaNullHeights.SiegelMatrices.LeftEqAddAddPowChar

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

def PrimeDepCondition_2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [CommRing K] (a b c : K),
    depInProof_6 p a b = depInProof_6 p b a ∧
      depInProof_6 p a b + depInProof_6 p (a + b) c = depInProof_6 p b c + depInProof_6 p a (b + c) ∧
      depInProof_6 p (c * a) (c * b) = c ^ p * depInProof_6 p a b

def PrimeDerivationCondition : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (a b : K),
    D (depInProof_6 p a b) = (a + b) ^ (p - 1) * D (a + b) - a ^ (p - 1) * D a - b ^ (p - 1) * D b

def AdjoinRootCarrier : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ε : K),
    ∃ (V : Type) (_ : CommRing V) (first : V →+* K) (second : V → K),
      MapAddDepMapMulLeftEqAddData p first ε second ∧ Function.Bijective fun v => (first v, second v)

def ArithmeticAbelianHeightsCondition_227 : Prop := PrimeDepCondition_2 → AdjoinRootCarrier

def PrimeCharPCondition_72 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] [Algebra.FormallySmooth B A] (π : A →+* K) (ε : K) (δ : B → K),
    MapAddDepMapMulLeftEqAddData p (π.comp (algebraMap B A)) ε δ →
      ∃ δ' : A → K, MapAddDepMapMulLeftEqAddData p π ε δ' ∧ ∀ b, δ' (algebraMap B A b) = δ b

def ArithmeticAbelianHeightsCondition_260 : Prop := AdjoinRootCarrier → PrimeCharPCondition_72

def PrimeCharPCondition_132 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] (π : A →+* K) (h : A → K), MapAddDepMapMulLeftEqAddData p π 0 h → (∀ b, h (algebraMap B A b) = 0) →
      ∃ Λ : Ω[A⁄B] →+ K, (∀ a ω, Λ (a • ω) = π a ^ p * Λ ω) ∧
        ∀ a, Λ (KaehlerDifferential.D B A a) = h a

def PrimeCharPCondition_137 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K), ∃ E : Derivation R K K, ∀ z, E z = D^[p] z

def PrimeCharPCondition_118 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K) (v : K),
    D^[p - 1] (v ^ (p - 1) * D v) = v ^ (p - 1) * D^[p] v - D v ^ p

def IsDomainMatrixCondition : Prop :=
  ∀ (R S κ η : Type) [CommRing R] [IsDomain R] [CommRing S] [Fintype κ] [DecidableEq κ]
    (x : R →+* S) (v : η → κ → R) (j : η ↪ κ) (M : Matrix κ κ S),
    ¬ LinearIndependent R v → (∀ e i, M i (j e) = x (v e i)) → M.det = 0

def LinearIndependentMatrixCondition_2 : Prop :=
  ∀ (S κ L : Type) [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S),
    LinearIndependent S v → ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0

def MatrixMvPolynomialCondition_19 : Prop :=
  ∀ (R σ : Type) [CommRing R] (g r : ℕ)
    (M : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) (MvPolynomial σ R)),
    (∀ i a, (M i (.inl a)).totalDegree ≤ 1) → (∀ i b, (M i (.inr b)).totalDegree = 0) →
      M.det.totalDegree ≤ g

def SubmoduleGradedAlgebraCondition : Prop :=
  ∀ (k T : Type) [Field k] [CommRing T] [Algebra k T] (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜]
    (U : Set kˣ) (c : T) (e : ℤ), U.Infinite →
    (∀ t ∈ U, ∃ σ : T →ₐ[k] T, (∀ d, ∀ a ∈ 𝒜 d, σ a = (t : k) ^ d • a) ∧ σ c = (t : k) ^ e • c) →
      c = 0 ∨ ∃ d : ℕ, (d : ℤ) = e ∧ c ∈ 𝒜 d

def IsDomainMvPolynomialCondition_3 : Prop :=
  ∀ (k T σ : Type) [Field k] [CommRing T] [IsDomain T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T) (U : Set k), U.Infinite →
    (∀ z ∈ U, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def InfiniteCondition : Prop :=
  ∀ (k Λ D : Type) [Field k] [Infinite k] [Fintype Λ] [Finite D] (S : D → Type)
    [∀ j, Field (S j)] [∀ j, Algebra k (S j)] (v : ∀ j, Λ → S j), (∀ j, v j ≠ 0) →
      ∃ c : Λ → k, ∀ j, ∑ l, c l • v j l ≠ 0

def PrimeCharPCondition_81 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p],
    MapAddDepMapMulLeftEqAddData p (WittVector.constantCoeff : WittVector p K →+* K) 1 fun w => w.coeff 1

end Arithmetic.AbelianHeights.PDerivationLifts
