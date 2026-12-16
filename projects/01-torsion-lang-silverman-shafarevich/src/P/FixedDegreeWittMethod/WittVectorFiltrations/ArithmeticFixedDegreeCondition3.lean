import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def mvPolynomialWittVector_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (mvPolynomialWittVector p K x (ρ i))

def CoeffDegreeCondition (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, OfEquivEquivCondition p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def wittVectorEval_3 (x : Pt p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) : idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def PrimeCharPCondition_99 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) →
    ∃ g, CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g

def PrimeCharPCondition_108 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ submoduleDep p _ K 1 k →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) → CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
  SubmoduleCondition p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PrimeCharPCondition_105 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ submoduleDep p _ K 1 k → AevalIdentityMatrixDependent_2 p m ρ t k Q →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) → FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, mapDomainEqDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I ∈
      submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PrimeCharPCondition_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ submoduleDep p _ K 1 k →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w c (v l a)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (mvPolynomialWittVector_8 p ρ x) g →
  (∀ I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I' ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, mapDomainEqDegree p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittVectorEval_3 p m x g Q).coeff I' ∈
      submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, mapDomainEqDegree p I a + 3 * p ^ m ≤ t * p ^ m → (filterInProof_3 p m x v Q).coeff I ∈
    (𝔅 ⊔ submoduleInProof_57 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (mvPolynomialWittVector p K x (ρ i.1)) fun a => ∑ l, mvPolynomialWittVector p K x (pderiv l (ρ i.1)) * v l a) *
      submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S),
  k < t → AevalIdentityMatrixDependent_2 p m ρ t k Q → IsUnit (mvPolynomialWittVector p K x (matrixDependent ρ)) → Q = 0

def ArithmeticFixedDegreeCondition_39 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → AddSubgroupMvPolynomialCondition → PrimeCharPCondition_99
def ArithmeticFixedDegreeCondition_42 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_108
def ArithmeticFixedDegreeCondition_34 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_105
def ArithmeticFixedDegreeCondition_51 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19 → PrimeCharPCondition_80

end Arithmetic.FixedDegree
