module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

def AlgebraMapLamCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.algebraMapInProof ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : TotalDegreeRegularCondition) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.LowStepFtopData (lam ^ c) Y → w.SubalgebraIdealCondition ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω β q n (elimEqMatrix j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def NeZeroMeasurableConditionCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.AlgebraMapCondition_4 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def AlgebraMapLogCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : PairMemDomUpperData L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.RpowNonnegCondition c' sc g → w.algebraMapInProof ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (finiteTypeEqSpec : Fin k → TowerConstantsImpl g Lp) (iA tA : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (infinitePlaceInProof : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ infinitePlaceInProof ∧ infinitePlaceInProof ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (finiteTypeEqSpec α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (tA α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < tA α → (finiteTypeEqSpec α).finiteTypeEqSpec i = 1) ∧ (∀ α i, tA α ≤ i → (finiteTypeEqSpec α).finiteTypeEqSpec i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (finiteTypeEqSpec α).rangeIndicator μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (finiteTypeEqSpec α).rangeIndicator (r α * μ) ≤ (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (finiteTypeEqSpec α).n ≤ 4 * (∑ α, r α) * infinitePlaceInProof + k * ℓ ^ c ∧
      ∀ (hOrd hBBound_13 : L ≃ₐ[ℚ] L) (powIdentityMembership : ℕ) [NeZero powIdentityMembership] (algebraMapIffMul : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ powIdentityMembership → Real.log powIdentityMembership ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ algebraMapIffMul (finiteTypeEqSpec α).n + 1 ∧ algebraMapIffMul (finiteTypeEqSpec α).n + 1 ≤ powIdentityMembership ∧
          Real.exp (ℓ ^ c) ≤ algebraMapIffMul (finiteTypeEqSpec α).n + 1) →
        ∀ (adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition sc₁ hOrd (algebraMapIffMul (finiteTypeEqSpec α).n + 1) (g.icoIndicator (iA α) (tA α)))
          (JB : ∀ α, w.AtTopMeasureCondition sc hBBound_13 powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α))),
          w.GenusTailGtCondition adjoinMembership_3 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (algebraMapIffMul (finiteTypeEqSpec α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.GenusTailGtCondition JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end ZeroFreeHalfPlane.Field.QuantitativeImpl
