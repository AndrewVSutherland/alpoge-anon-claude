import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearCharZero_2 : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ModelInProof S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def ContainsSpecialLinearCharZero_10 : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : CardZModCondition g M m) t, ModelInProof S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def ContainsSpecialLinearCharZero_5 : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ HsImpl T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ IntegralClosureBounds.asIdealEqP T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : SequenceOfBlowupsCondition.MvPolynomialTotalDegreeCondition_2 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    submoduleInProof_10 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = mvPolynomialInProof_16 (mvPolynomialInProof_26 J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : subringInProof_12 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      SequenceOfBlowupsCondition.subInProof_4 (Q.P k) (padicIntDistinct fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[submoduleMatrix_5 T] L) k, σ (b k) ≠ b k → ∃ x ∈ subringInProof_12 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * mvPolynomialInProof_8 T J) ^ i
def SubringContainsSpecialLinear_10 : Prop := ∀ g M m n, subringInProof g M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    MvPolynomialSubmoduleSubgroupData I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = padicIntDistinct (fun i => val ev (T i)) ∧ linearIndependentIff p.2 = τ ∧ spanIff p.2 = τ' ∧ p.2.2 = S
def SubringConditionMvPolynomial : Prop := ∀ g M m n, subringInProof g M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ → LieSymCondition c Y 𝒮
def ContainsSpecialLinearCharZero_11 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPositionImpl g L), ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.SubringLamCondition I c₀ l ξ →
  (∀ k, G.ζ k ∈ subringInProof_15 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ subringInProof_15 T ∧ 2 ^ g * N * G.U' a ∈ subringInProof_15 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) ∧ ∀ i, HsImpl T (x i) (X ^ c) (2 ^ X ^ c)
def BinaryPolynomialIsAlgClosedCondition_2 : Prop := ∀ g M m n, subringInProof g M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPositionImpl g L), ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.SubringLamCondition I c₀ l ξ →
  FiniteDimensional (submoduleMatrix_5 T) (G.K T ξ) ∧ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ≤ (X + l) ^ c

end SiegelModularVarieties.GaloisOrbitLemmas
