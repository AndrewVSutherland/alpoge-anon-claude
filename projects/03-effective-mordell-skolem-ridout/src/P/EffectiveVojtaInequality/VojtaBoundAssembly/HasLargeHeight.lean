module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.DisjointUnion

@[expose] public section

noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset Fintype

def SpaceContinuousOnCondition : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, FilterCondition_2 A b → expBound b Z ≤ L) → ContDiffOnContinuousOnCondition A Z L) ∧
  (ContDiffOnContinuousOnCondition A Z L → 0 ≤ L → ∀ b, FilterCondition_2 A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → expBound b Z ≤ L * √(disjointUnionImpl b Y) ^ #I)

def CorollariesCondition_471 : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  NumberFieldFinrankCondition_5 2 A 1 ∧ ∀ n, ∃ M, NumberFieldFinrankCondition_5 n A M ∧ ∀ M', NumberFieldFinrankCondition_5 n A M' → M ≤ M'

def FrameDerivationCondition_2 : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  NumberFieldFinrankCondition_5 (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, fixCut A b s ^ 2 ≤ M * ∏ i, eNNRealLeMetric (b i) A

def CardCondition_69 : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → NumberFieldFinrankCondition_5 (2 * l) A M → NumberFieldFinrankCondition_5 (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → WNonnegCondition A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      ContDiffOnContinuousOnCondition A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → ContDiffOnContinuousOnCondition A Z √(M₀ * M))

open Classical in
def CorollariesCondition_43 : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - wNonneg ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def WNonnegCondition_3 : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, wNonneg ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with wNonneg ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def UniformlyEncardCondition : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def ArithmeticGeneratorsCondition : Prop := ∀ (K : Type) [Field K] (X : CountableCardCondition K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, wNonneg ω χ u u' = X.size (u / u')

def ValuationIdentityCondition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, valuationIdentity (X.val p) (z b) ≤ valuationIdentity (X.val p) (z a)) ∧ ∃ b ≠ a, valuationIdentity (X.val p) (z a) ≤ valuationIdentity (X.val p) (z b)

def HasLargeHeightImpl : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.computableGt_3 z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def CardValuationIdentityCondition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |valuationIdentity (X.val p) (z a) - valuationIdentity (X.val p) (z b)| ≤
      2 * stepBoundInProof_2 (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.grpOver (∑ j ∈ τ, z j))

def CardValuationIdentityCondition_2 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | valuationIdentity (X.val p) (z i) ≠ 0} ≤ 2 → |valuationIdentity (X.val p) (z a) - valuationIdentity (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.mvPolynomialInProof_4 S (∑ j ∈ τ, z j) (z i) p

def SubmoduleCondition_12 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.cardBound (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.productSubmodules_3 S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.inlGt S (∑ j ∈ τ, z j) (z i)

def CardFilterConditionCondition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), NumberFieldFinrankCondition_5 (card ι) A M → FilterCondition_2 A b → WNonnegCondition A Z → 0 < V →
  0 < t → (∀ p ∉ S, disjointUnionImpl b {u ∈ A | X.size u < 2 * V ∧ valuationIdentity (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.computableGt_3 z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.productSubmodules_3 S I z) →
    expBound b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * disjointUnionImpl b (X.indicatorIdentity A r V)

def CardFilterConditionCondition_2 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UltrafilterTendstoTendstoCharZero A l q B M M₀ → card ι = 2 * l → FilterCondition_2 A b →
  WNonnegCondition A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, WNonnegCondition_2 l z ∧ V ≤ X.computableGt_3 z ∧ X.computableGt_3 z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.inlGt S (∑ j ∈ τ, z j) (z i)) →
    expBound b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * disjointUnionImpl b (X.indicatorIdentity A r V)

def CardFilterConditionCondition_3 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UltrafilterTendstoTendstoCharZero A l q B M M₀ → card ι = 2 * l →
  DepthSizeDepthCondition (2 * l) ρ r t q → FilterCondition_2 A b → WNonnegCondition A Z → 1 ≤ V →
  (∀ z ∈ Z, WNonnegCondition_2 l z ∧ V ≤ X.computableGt_3 z ∧ X.computableGt_3 z < 2 * V ∧ V ≤ ρ * X.cardBound (z i₀) z) →
    expBound b Z ≤ arithmeticSupportCard (2 * l) r t B M M₀ * disjointUnionImpl b (X.indicatorIdentity A r V)

def CardFilterCondition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UltrafilterTendstoTendstoCharZero A l q B M M₀ → card ι = 2 * l →
  DepthSizeDepthCondition (2 * l) ρ r t q → FilterCondition_2 A b → WNonnegCondition A Z →
  (∀ z ∈ Z, WNonnegCondition_2 l z ∧ 2 * X.computableGt_3 z ≤ ρ * (1 + X.cardBound (z i₀) z)) →
    expBound b Z ≤ √(B * M₀ * M) + arithmeticSupportCard (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def InjectiveAevalCondition : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : CountableCardCondition K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.UltrafilterTendstoTendstoCharZero A l q B M M₀ → card ι = 2 * l →
  DepthSizeDepthCondition (2 * l) ρ r t q → FilterCondition_2 A b → WNonnegCondition A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, WNonnegCondition_2 l z ∧ 2 * X.cardBound o z ≤ ρ * (1 + X.cardBound (z i₀) z)) →
    expBound b Z ≤ √(B * M₀ * M) + arithmeticSupportCard (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def NumberFieldLogHeightCondition : Prop := ∀ n : ℕ, 4 ≤ n → DepthSizeDepthCondition n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def SubmoduleNumberFieldCondition_5 : Prop := ∀ (K : Type) [Field K] (X : CountableCardCondition K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.UltrafilterTendstoTendstoCharZero A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → NumberFieldFinrankCondition_5 (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def PrimeAlgebraicNumbersPadicAlgClMul : Prop := ∀ (K : Type) [Field K] (X : CountableCardCondition K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.FormsNcardCondition (2 ^ (120 * l)) B → NumberFieldFinrankCondition_5 (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def CardConditionHasLargeHeightCondition_3 : Prop := FrameDerivationCondition_2 → CardCondition_69
def HasLargeHeightSubmoduleCondition_2 : Prop := CorollariesCondition_43 → WNonnegCondition_3
def HasLargeHeightSubmoduleCondition : Prop := ValuationIdentityCondition → HasLargeHeightImpl
def SubmoduleConditionCardCondition_2 : Prop := ValuationIdentityCondition → CardValuationIdentityCondition_2
def LiftBoundConditionCondition : Prop := CardValuationIdentityCondition → CardValuationIdentityCondition_2 → SubmoduleCondition_12
def CardConditionHasLargeHeightCondition : Prop := SpaceContinuousOnCondition → CardFilterConditionCondition
def CardConditionHasLargeHeightCondition_2 : Prop := SpaceContinuousOnCondition → CardCondition_69 → HasLargeHeightImpl → CardFilterConditionCondition_2
def SubmoduleConditionCardCondition : Prop := SubmoduleCondition_12 → CardFilterConditionCondition → CardFilterConditionCondition_2 → CardFilterConditionCondition_3
def CardConditionLiftConditionCondition : Prop := SpaceContinuousOnCondition → CardCondition_69 → CardFilterConditionCondition_3 → CardFilterCondition
def LiftConditionCardConditionCondition : Prop := CardFilterCondition → InjectiveAevalCondition
def LiftCondition_71 : Prop := SpaceContinuousOnCondition → CardCondition_69 → WNonnegCondition_3 → UniformlyEncardCondition → ArithmeticGeneratorsCondition → NumberFieldLogHeightCondition → InjectiveAevalCondition → SubmoduleNumberFieldCondition_5
def FamCondition : Prop := CorollariesCondition_471 → SubmoduleNumberFieldCondition_5 → PrimeAlgebraicNumbersPadicAlgClMul

end Corollaries.LaplacianWNonnegTheory
