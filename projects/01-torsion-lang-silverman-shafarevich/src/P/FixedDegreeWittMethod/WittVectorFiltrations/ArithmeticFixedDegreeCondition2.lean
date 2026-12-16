import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def wittVectorEval {S σ ν : Type} [CommRing S] (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    Pt p (σ ⊕ ν) (idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def idealInProof_12 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (idealMvPowerSeries S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def PrimeCharPCondition_154 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : MatrixCoeffCarrier K (m + 1) ν), 2 * m + 2 ≤ Γ →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
    ev K _ (fun i => mvPolynomialWittVector p K (wittVectorEval p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (mvPolynomialWittVector p K x (ρ i)) +
          aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ idealInProof_12 p m Γ T (σ ⊕ ν) S

def PrimeCharPCondition_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : MatrixCoeffCarrier K (m + 1) ν) (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1),
  M ∈ submoduleDep_3 p (fun _ : ν => m + 1) K 1 t ⊓ submoduleDep p (fun _ : ν => m + 1) K 1 k →
  ∑ i, mapDomainEqDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ submoduleInProof_57 p K (m + 1) k r

def PrimeCharPCondition_187 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g → B ∈ submoduleDep p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (wittVectorEval p m x g) B).coeff I ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_173 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) → FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
    ∃ V : idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (mvPolynomialWittVector p K (wittVectorEval p m x g) (matrixDependent ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        idealInProof_12 p m Γ T (σ ⊕ ν) S

def ArithmeticFixedDegreeCondition_13 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_154
def ArithmeticFixedDegreeCondition_17 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_187
def ArithmeticFixedDegreeCondition_14 : Prop :=
  UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_173

end Arithmetic.FixedDegree
