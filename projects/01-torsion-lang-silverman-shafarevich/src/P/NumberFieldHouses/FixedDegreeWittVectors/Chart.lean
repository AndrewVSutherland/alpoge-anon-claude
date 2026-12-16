import P.NumberFieldHouses.FixedDegreeWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

def SubmoduleLenCondition_2 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → SubmoduleLenCondition 𝒪 𝓡 𝓕 len

def PrimeSupportCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι]
  (P : MatrixCoeffCarrier K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, mapDomainEqDegree p b l ≤ d * p ^ m) → P ∈ submoduleDep p _ K 1 d

def PrimeCondition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (I : ProjectiveVarietiesCondition fun _ : ι => m + 1), asIdealEqP p 1 I = (∑ l, mapDomainEqDegree p I l : ℕ) / (p : ℝ) ^ m

def PrimeCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : MatrixCoeffCarrier K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → SubmoduleDepWittVectorCondition p m K Q D k e ε N →
    SubmoduleDepWittVectorCondition p m K Q D k' e ε N

def PrimeCharPCondition_71 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (Q : MatrixCoeffCarrier K (m + 1) ι) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1), Q ∈ submoduleDep p _ K 1 d → (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  (∀ l k, OfEquivEquivCondition p K (m + 1) w c (ν l k)) → (filterInProof_3 p m x ν Q).coeff I ∈ submoduleInProof_17 p K (m + 1) w (c * d : ℕ)

def PrimeCondition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S] [Algebra K S]
  (n k k' : ℕ) (r : Pt p κ S) (e : κ' → κ), k ≤ k' → submoduleInProof_57 p K n k (r ∘ e) ≤ submoduleInProof_57 p K n k' r


structure ShapeKindData.PrimeCharPMvPolynomialWittVectorData {s r : ℕ} {φ : Type} (P : ShapeKindData s r φ) (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
    (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  addLtCard : P.NumberFieldLogHeightCondition W T θ g
  degree_lt : D + 1 ≤ T
  normLePow : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  hGLtP : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  primeCharP_3 : SupportNatAbsCondition p m K ρ D W θ Q
  valuationIff_16 : AevalIdentityMatrixDependent_2 p m ρ θ g Q
  aevalPderiv : FilterAevalIdentityCondition_2 p m B (T - 1) Q
  completionIdentityGt : P.SignIdentityWittVectorCondition z D W T e t
  units : P.FieldIdentitySubmatrixCondition z (FilterAevalIdentityCondition p m K w g)
  matrixDependent_2 : FilterAevalIdentityCondition p m K w g (mvPolynomialWittVector p K z.x (matrixDependent ρ))
  elements : P.EvalIdentityShapeCondition z (OfEquivEquivCondition p K (m + 1) w g)

namespace ShapeKindData
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : ShapeKindData s r φ) (z : IterateClass s r φ R)
def matrixInProof_75 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.fieldIdentity z j l k
def chartImpl (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse (z.u (P.shape f).real))
def UnivSupCondition_2 (p m T j : ℕ) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ mapDomainEqDegree p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, mapDomainEqDegree p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * mapDomainEqDegree p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end ShapeKindData

def submoduleInProof_89 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : ShapeKindData s r φ) (z : IterateClass s r φ (WittVector p S)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.UnivSupCondition_2 p m T j I ∧ (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I = c}

def submoduleInProof_161 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : IterateClass s r φ (WittVector p S)) :
    Submodule K S :=
  submoduleInProof_57 p K (m + 1) k (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def wittVector_39 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def wittVector_36 (m D n : ℕ) : ℕ := wittVector_39 m D n * ((n - 1) * (D + 1) + 1)


def PrimeCharPCondition_171 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, mapDomainEqDegree p I i + P.y s * p ^ m < r * T * p ^ m →
  (filterInProof_3 p m z.x (P.matrixInProof_75 z s) Q).coeff I ∈
    (𝔅 ⊔ submoduleInProof_161 p m k ρ z) * submoduleInProof_17 p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_150 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) * (filterInProof_3 p m z.x (P.chartImpl z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_151 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → (∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I ∈ 𝔅) →
  ∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.chartImpl z j f) Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_92 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → (∀ I' : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, mapDomainEqDegree p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * mapDomainEqDegree p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleInProof_17 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)


def PrimeCharPCondition_194 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)), P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.matrixInProof_75 z j = 1 ∧ P.matrixInProof_75 z j * M = 1 ∧
    ∀ i l, OfEquivEquivCondition p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def PrimeCharPCondition_181 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ), P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  submoduleInProof_89 p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_149 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  Γ = wittVector_39 m D (s + r) → θ' ≤ wittVector_36 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  submoduleInProof_89 p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  SubmoduleCondition p m Γ (θ' + 1) z.x Q (𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def PrimeCharPCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1)) (f : φ), P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → SubmoduleCondition p m Γ θ' z.x Q (𝔄 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → submoduleInProof_89 p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  submoduleInProof_89 p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ submoduleInProof_161 p m k ρ z) * submoduleInProof_17 p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) : Submodule K S) : Set S)

def PrimeCharPCondition_179 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → SubmoduleCondition p m (wittVector_39 m D (s + r)) (wittVector_36 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z none f) k ⊔ 𝔅 * submoduleInProof_17 p K (m + 1) w k) ∧
    ∃ y ∈ submoduleInProof_17 p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def PrimeConditionCondition_3 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_56 → PrimeCharPCondition_54 → PrimeSupportCondition_2 → PrimeCondition_8 → PrimeCharPCondition_171
def PrimeConditionCondition_8 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_53 → PrimeCondition_17 → PrimeSupportCondition_2 → PrimeCharPCondition_150
def WittVectorCondition_8 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_5 → PrimeCharPCondition_151
def WittVectorCondition_7 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_20 → PrimeCharPCondition_34 → PrimeSupportCondition_2 →
  PrimeCharPCondition_150 → PrimeCharPCondition_151 → PrimeCharPCondition_92
def WittVectorCondition_9 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_194
def PrimeConditionCondition_9 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_5 → PrimeCharPCondition_194 → PrimeCharPCondition_181
def PrimeConditionCondition_2 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeShiftCondition_2 → PrimeSupportCondition_2 → PrimeCharPCondition_194 → PrimeCharPCondition_149
def PrimeConditionCondition_7 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_20 → PrimeSupportCondition_2 → PrimeCharPCondition_171 → PrimeCharPCondition_92 → PrimeCharPCondition_181 →
  PrimeCharPCondition_3
def PrimeConditionCondition_4 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCondition_14 → ∀ G, PrimeCharPCondition_11 G → PrimeCharPCondition_179 G
def PrimeConditionCondition_5 : Prop := SubmoduleLenCondition_2 → UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeSupportCondition_2 → PrimeCharPCondition_71 → PrimeCondition_8 →
  PrimeCondition_14 → PrimeCharPCondition_3 → PrimeCharPCondition_149 → ∀ G, PrimeCharPCondition_179 G → LenCondition G

end Arithmetic.FixedDegree
