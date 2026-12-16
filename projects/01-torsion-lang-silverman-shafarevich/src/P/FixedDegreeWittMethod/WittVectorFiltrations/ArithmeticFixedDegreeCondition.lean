import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def wittVectorAevalIdentity_5 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : Pt p (σ ⊕ ν) (idealMvPowerSeries S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * aevalIdentity p (fun _ : κ => m + 1) S a

def evalWittVector_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : Pt p (σ ⊕ ν) (idealMvPowerSeries S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittVectorAevalIdentity_5 p m v) (mvPolynomialWittVector_8 p ρ x l)

def pderivInProof (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : Pt p (ν × A) S :=
  fun i => ∑ l, mvPolynomialWittVector p K x (pderiv l (ρ i.1)) * v l i.2

def submoduleInProof_201 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (pderivInProof p ρ x v A)).toLinearMap
    (submoduleDep_3 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      submoduleDep p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def PrimeCharPCondition_161 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν))
  (x : Pt p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ submoduleDep p _ K 1 k →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I' ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PrimeCharPCondition_172 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ submoduleDep p _ K 1 k → CoeffDegreeCondition p m K w d ((θ + k + 1) * p ^ m) (mvPolynomialWittVector_8 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (filterInProof_3 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v)
        (wittVectorEval_3 p m x g Q)).coeff I

def PrimeCharPCondition_156 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, mapDomainEqDegree p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, mapDomainEqDegree p I a + U ∧ U ≤ ∑ a ∈ A, mapDomainEqDegree p I a),
        submoduleInProof_201 p m ρ x v A U * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def ArithmeticFixedDegreeCondition_29 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_161
def ArithmeticFixedDegreeCondition_41 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_172
def ArithmeticFixedDegreeCondition_32 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_156
def ArithmeticFixedDegreeCondition_30 : Prop :=
  UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_161 → PrimeCharPCondition_172 → PrimeCharPCondition_156 →
    PrimeCharPCondition_80

end Arithmetic.FixedDegree
