module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ScIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def DualCondition_3 (w : PairMemDomUpperData L) (c₁ k : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (sc' : UltrafilterTendstoAtTopRepData) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.RpowNonnegCondition c₁ sc' g

structure AdjoinMembershipNeZeroScData (w : PairMemDomUpperData L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (adjoinMembership : κ → ℕ)
    [∀ α, NeZero (adjoinMembership α)] (powIdentityMembership : ℕ) [NeZero powIdentityMembership] where
  sc : UltrafilterTendstoAtTopRepData
  sc₁ : UltrafilterTendstoAtTopRepData
  g : TendstoFinsetSumCondition
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  logBound : w.RpowNonnegCondition c sc g
  hPowBound_8 : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : valuationSubringInProof L
  hEqInProof_12 : p₀.1.P = q₀
  hPrimeDiscrEqOne : (q₀ : ℕ) ∈ identityFrobeniusPrimes L
  hSubalgebraBound : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  finiteTypeEqSpec : κ → TowerConstantsImpl g Lp
  iA : κ → ℕ
  tA : κ → ℕ
  monotoneLe_2 : g.K ≤ 2 * Lp
  hExpLeMul : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K
  hOneIdentity_8 : ∀ α i, iA α ≤ i → i < tA α → (finiteTypeEqSpec α).finiteTypeEqSpec i = 1
  hValueEqZero_6 : ∀ α i, tA α ≤ i → (finiteTypeEqSpec α).finiteTypeEqSpec i = 0
  hLe_23 : ∀ α, (finiteTypeEqSpec α).n ≤ sc.n
  Qs : Finset Nat.Primes
  hValuationConditionDistinct : ∀ Q ∈ Qs, ValuationCondition L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (tA α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  hAdjoinMembershipEqProd : ∀ α, adjoinMembership α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  hAdjoinMembershipIdentity : ∀ α, powIdentityMembership = adjoinMembership α * v' α
  hCardBound_2 : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((finiteTypeEqSpec α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  hPowBound_28 : sc.T ^ c ≤ (v₁ : ℝ)
  hPowLeProd : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  hCardLeZ_2 : (Fintype.card w.D : ℝ) * Real.log powIdentityMembership ≤ z
  mulLeDim : z ≤ sc.T
  adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition sc₁ 1 (adjoinMembership α) (g.icoIndicator (iA α) (tA α))
  JB : ∀ α, w.AtTopMeasureCondition sc σ powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α))
  R : ℝ
  DA : ℝ
  basisDerivation_2 : ℝ
  ε : ℝ
  adjoinMembership_5 : w.GenusTailGtCondition adjoinMembership_3 R DA ε
  basisDerivation_3 : w.GenusTailGtCondition JB R basisDerivation_2 ε
  hOneLeR_2 : 1 ≤ R
  hPowBound_26 : R ^ c ≤ g.β
  hLe_38 : DA ≤ sc.G
  hBasisDerivationBound : basisDerivation_2 ≤ sc.G
  hValueNonneg_6 : 0 ≤ ε
  cardDepLe : ε ≤ 1
  Ps : Finset (valuationSubringInProof L)
  hAlgebraMapStrictBound : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.algebraMapInProof < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (tA α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → valuationSubringInProof L → ℝ
  valuationSubringInProof_6 : valuationSubringInProof L → ℝ
  hMulIdentity_4 : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  sLeCard : ∀ α p, s α p ≤ valuationSubringInProof_6 p
  hValuationSubringNonneg : ∀ p, 0 ≤ valuationSubringInProof_6 p
  a₂ : ℝ
  hLe_25 : g.β / sc.T ≤ a₂
  hMulBound_11 : a₂ ≤ g.β * sc.T
  hExpBound_5 : ∀ α, g.β * Real.exp (tA α * g.η) ≤ a₂
  sc' : UltrafilterTendstoAtTopRepData
  scInProof_3 : UltrafilterTendstoAtTopRepData
  scInProof : UltrafilterTendstoAtTopRepData
  scInProof_5 : UltrafilterTendstoAtTopRepData
  inner' : DualCondition_3 w c₁ 20 sc g sc'
  dualCondition_2 : DualCondition_3 w c₁ k sc g scInProof
  n₁' : scInProof_3.n = 1
  ω₁' : scInProof_3.ω = sc'.ω
  T₁' : scInProof_3.T = sc'.T
  e₁' : scInProof_3.e = sc'.e
  τ₁' : scInProof_3.τ = sc'.τ
  hScIdentity : scInProof_3.G = sc'.G
  hScIdentity_3 : scInProof_3.lo = sc'.lo
  Y₁' : scInProof_3.Y = sc'.Y
  hOneIdentity_9 : scInProof_5.n = 1
  hEqInProof_18 : scInProof_5.ω = scInProof.ω
  hEqInProof_20 : scInProof_5.T = scInProof.T
  hEqInProof_23 : scInProof_5.e = scInProof.e
  hEqInProof_21 : scInProof_5.τ = scInProof.τ
  hEqInProof_22 : scInProof_5.G = scInProof.G
  hEqInProof_17 : scInProof_5.lo = scInProof.lo
  hEqInProof_15 : scInProof_5.Y = scInProof.Y
  N : ℕ
  valuePos_7 : 0 < N
  posCardLe : sc'.T ^ c₁ ≤ N
  expBound_3 : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end ZeroFreeHalfPlane.Field.QuantitativeImpl
