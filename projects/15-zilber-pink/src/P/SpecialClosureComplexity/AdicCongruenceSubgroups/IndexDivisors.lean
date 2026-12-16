import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix NumberField
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open E (snocLast)
open SpecialClosureComplexity (algebraMapIdentity_3 InlCondition MatrixSubmoduleCondition_5 MatrixZModCondition SubmoduleSubmoduleCondition SubmoduleEqvCondition SubalgebraInsertCondition LogCardCondition_3 AtTopHQCondition SubringPullCondition)
open InvariantKernel (matrixInProof_8 instValuationSubringMax)
open W (aevalIff_2 matrixInProof_6)

def StarIdentityConstantCoeffCondition {D : Dt} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → FlipCondition D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* SubsemiringDepSubringCondition D.n l) : Prop :=
  ∀ g, ϱ g ∈ subgroupInProof_7 D.L l ∧ ∀ N : ℕ, 0 < N → matrixInProof_25 (subIffIdeal l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - idealEqTop _ (ρ g N))
def SubringCharZeroCondition_2 : Prop := ∀ (D : Dt) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : valuationSubringInProof l), InlCondition D ρ → ∃ ϱ : Γ →* SubsemiringDepSubringCondition D.n l, StarIdentityConstantCoeffCondition ρ ϱ ∧
  ∀ g, matrixValuationSubring v (ϱ g) ∈ mvPolynomialInProof_23 D.L v.toVal 1 ∧ ∀ U, (MatrixSubmoduleCondition_5 U (ρ g) → ∀ a ∈ integralBound U, matrixValuationSubring v (ϱ g) ∈ rangeIdentity_2 a) ∧
    (SupportMonomialCondition (ρ g) U U → ∀ a ∈ integralBound U, (matrixValuationSubring v (ϱ g)).1 *ᵥ a ∈ integralBound U) ∧ ∀ (D' : Dt) ρ' (realInProof_38 : Γ →* SubsemiringDepSubringCondition D'.n l) β, StarIdentityConstantCoeffCondition ρ' realInProof_38 →
      AdelicGaloisAction.MatrixCastCondition_2 (ρ g) (ρ' g) U β β → ∀ a ∈ integralBound U, (matrixValuationSubring v (realInProof_38 g)).1 *ᵥ matrixInProof_8 β *ᵥ a = matrixInProof_8 β *ᵥ (matrixValuationSubring v (ϱ g)).1 *ᵥ a
def DualCondition {D D' : Dt} (i : subalgebraInProof D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → FlipCondition D.n ℤ) (ρ' : Γ → ℕ → FlipCondition D'.n ℤ) : Prop := InlCondition D ρ ∧
  ((∀ g, MatrixSubmoduleCondition_5 i.𝔱 (ρ g)) ∨ (∀ g, MatrixSubmoduleCondition_5 i.divisorsInProof_3 (ρ g)) ∨ (InlCondition D' ρ' ∧
    ∀ g, SupportMonomialCondition (ρ g) i.U i.U ∧ MatrixSubmoduleCondition_5 (algebraMapIdentity_3 D i.U i.t) (ρ g) ∧ AdelicGaloisAction.MatrixCastCondition_2 (ρ g) (ρ' g) i.U i.β i.β))
def subgroupEquiv_4 {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} (τ : periodPair_4 s) (l : PrImpl) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ comapIffValuation_2 (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ integralBound (algebraMapIdentity_3 D i.U i.t), rangeIdentity_2 a) ⊓ intermediateFieldAlgebraicClosure D.L (τ.v l).toVal τ.h (τ.r l)
def SubgroupEquivComapCondition : Prop := DerivationSubringCondition fun C D _ i _ _ s => ∀ τ : periodPair_4 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* SubsemiringDepSubringCondition D.n l), DualCondition i ρ ρ' →
  StarIdentityConstantCoeffCondition ρ ϱ → let Γ₁ := (subgroupEquiv_4 τ l).comap ((matrixValuationSubring (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def MvPolynomialFactorizationCondition : Prop := FinrankConditionDimCondition fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  matrixValuationSubring (τ.v l) k ∈ subgroupEquiv_4 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def InlConditionSubgroupEquivCondition : Prop := ∀ C₃ : ℕ, FinrankConditionDimCondition fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.subringMvPolynomial →
    (∀ q ∈ κ.g.subringMvPolynomial, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map existsIsUnitFactorial) → SubalgebraInsertCondition κ.g.Γ κ.M (κ.b.algebraicIndependentEqZero R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, InlCondition D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* SubsemiringDepSubringCondition D.n l, StarIdentityConstantCoeffCondition ρ ϱ →
      let Γ₁ := (subgroupEquiv_4 τ l).comap ((matrixValuationSubring (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def SubalgebraLogCondition : Prop := IsAlgClosedIsTranscendenceBasis fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (subalgebraInProof_2 D₁.n)) (X : ℝ), D₁.n ≤ n → MatrixZModCondition D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ MvPolynomialIsHomogeneousCondition_2 M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → LogCardCondition_3 Γ M (b.algebraicIndependentEqZero R) n X

def mvPowerSeriesDvdDiagonal (D : Dt) (x : MatrixMvPolynomialCondition D.n ℝ) (g : subalgebraInProof_2 D.n) : ℝ := (matrixInProof_21 D.L x * matrixInProof_6 g⁻¹.1 * matrixInProof_21 D.L x * matrixInProof_6 g.1).trace
def UltrafilterDerivationCondition_2 : Prop := ∀ (D : Dt) (g : subalgebraInProof_2 D.n) (π π₀ θ : FlipCondition D.n ℂ), ∀ x ∈ D.X, MvPolynomialIsHomogeneousCondition D.L g.1 → θ = (matrixInProof_21 D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * matrixInProof_8 g.1 * π₀ * matrixInProof_8 g⁻¹.1).trace; ‖ξ‖ ≤ mvPowerSeriesDvdDiagonal D x g ∧ (ξ = 0 → π * matrixInProof_8 g.1 * π₀ = 0)
def AnalyticOnNhdMetricCondition_2 : Prop := ∀ n, ∃ c : ℕ, ∀ D : Dt, D.n ≤ n → ∀ y ∈ D.X, ∀ g : subalgebraInProof_2 D.n, D.Hom D g.1 →
  (instValuationSubringMax D y (aevalIff_2 g.1 y - y) ≤ 1 → ∀ j ≤ n, mvPowerSeriesDvdDiagonal D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.subMembership 3).map existsIsUnitFactorial →
    (Z + (isKillingDistinct D.L ℤ).det.natAbs + 2) ^ c * instValuationSubringMax D y (aevalIff_2 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (zeroLocusGt a)) ∧
      ad D.L ℚ (zeroLocusGt a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁)
def SubalgebraSubgroupFactorizationData.x' : MatrixMvPolynomialCondition κ.D₁.n ℝ := aevalIff_2 (idealEqTop ℚ κ.b.ι) i.x'
def SubalgebraSubgroupFactorizationData.subringInProof_7 (q₂ : ℕ) (a : subalgebraInProof_2 κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : PrImpl, (l ∉ τ.𝓛 → Bd (subIffIdeal l) ‖(q₂ : ℚ_[l])‖⁻¹ (existsCastSubmatrix l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * existsCastSubmatrix l a ∈ κ.g.K' l)
def SubalgebraSubgroupFactorizationData.Pa (A : FlipCondition κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ integralBound i.divisorsInProof_3,
  (s.R'.π j * κ.b.J' * matrixInProof_8 A * κ.b.J) *ᵥ a = 0
end
def SubringMatrixCondition_8 : Prop := FinrankConditionDimCondition fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.subringInProof_7 q₂ a → κ.subringInProof_7 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * matrixInProof_8 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      matrixInProof_8 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition i.F σ ρ) → ξ ≤ 1 ∧
      (ValuationAlgebraMapCondition (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def aevalIdentityEqArithmeticAction : Prop := FinrankConditionDimCondition fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.subringInProof_7 q₂ a → κ.subringInProof_7 q₂ a' →
  mvPowerSeriesDvdDiagonal κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.Pa (a * a'⁻¹).1
def MatrixEncardCondition : Prop := FinrankConditionDimCondition fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, MvPolynomialIsHomogeneousCondition_2 N d.1 ∧ κ.Pa d.1 ∧ A = matrixInProof_8 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def MonotoneCharZeroCondition : Prop := FinrankConditionDimCondition fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.subringInProof_7 q₂ a → y' = a.1 *ᵥ zeroLocusGt y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.Pa (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * instValuationSubringMax κ.D₁ κ.x' (isAdicCompleteIdeal y') < 1 → y = 0
def FullCondition_2 : Prop := FinrankConditionDimCondition fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.SubmoduleLiftCondition R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  SubmoduleEqvCondition κ.g.Γ κ.M (κ.b.algebraicIndependentEqZero R) i.p i.p' E Z r i.x'
def SubmoduleSizeNumberFieldCondition : Prop := ∀ S, InvariantKernel.EtaleCoordinatesCondition S → LieFullCondition → SubalgebraFactorialCondition → SubalgebraFinrankCondition_3 → SubmoduleLamCondition_2 → SubgroupAevalIffCondition → SubalgebraLogCondition → SubgroupEquivComapCondition → InlConditionSubgroupEquivCondition → FullCondition_2 → MatrixSubringCondition_7 → SubringPullCondition
end PureShimura.AdicIndexBounds
