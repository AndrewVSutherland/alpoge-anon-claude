module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.ResidueConePoints.ProjectiveLinePoints.Matrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixInProof_92 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) : ℕ := matrixInProof_105 (g.β * sc.T ^ 2) sc.T

namespace NeZeroAlgebraicNumbersNoneData
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
  (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)

def R₀ : ℕ := ⌈2 * divisorsImage.matrixInProof_19 * sc.T ^ 4⌉₊ + 4

def rangeIoiDivisorsImage_2 : ℝ := rangeIoi_9 sc.n divisorsImage.b

def D₁ : ℝ := rangeIoi_7 sc.n (divisorsImage.b (none, divisorsImage.τ)) (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ))

def singleIdentityLeD (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some γ, τ'))

end NeZeroAlgebraicNumbersNoneData

structure NeZeroAlgebraicNumbersDivisorsData {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
    {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  injectiveInProof_63 : Function.Injective cN
  hAddBound : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  hFNotMem : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : BinaryForms.Data w.W.M k
  hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = divisorsImage.R₀
  err : ℝ
  valueNonneg_13 : 0 ≤ err
  logLeMax : err ≤ g.β ^ 2 * sc.T ^ 30
  hPowLeDivisorsImage : ∀ v, (k : ℝ) ^ 2 * radius (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * divisorsImage.rangeIoiDivisorsImage_2 + err
  normEqProdCexp : (k : ℝ) ^ 2 * divisorsImage.rangeIoiDivisorsImage_2 - 2 * k * divisorsImage.D₁ - err ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2
  curBound : D.saturatedFiltration.ringHomEqSupport ≤ k * divisorsImage.D₁ + err
  cardBound_7 : 3 * radius (D.saturatedFiltration.fiber (0, 1)) ≤ err
  hSqrtLePow : Real.sqrt divisorsImage.rangeIoiDivisorsImage_2 ≤ g.β * sc.T ^ 3
  neg : ∀ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * rangeIoi_3 sc.n divisorsImage.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W)
  hLogLePow_2 : ∀ u : 𝓞 L, (∀ v, divisorsImage.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : MixedSampleSpace → Θ), IsUniformLocal Z → ∀ κ : Θ → 𝓞 L,
      eventProbability (fun o => κ (Z o) ≠ divisorsImage.V none o + u * divisorsImage.V (some (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr divisorsImage.j ∉ A₀ → (∀ γ ∈ A₀, IsDeterminedBy (divisorsImage.U γ) Z) →
      ∃ y : w.W.M.F, IsIntegerStepWithin y (matrixInProof_92 sc g) ∧ dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
        k * divisorsImage.singleIdentityLeD t A₀ - 2 * err ≤ D.saturatedFiltration.matrixLimUnder (toF (matrixInProof_31 (divisorsImage.τ • u))) y (matrixInProof_92 sc g)
  hTLePow : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : MixedSampleSpace → Θ), IsUniformLocal Z → ∀ κ : Θ → 𝓞 L,
      eventProbability (fun o => κ (Z o) ≠ divisorsImage.V (some (.inr divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr divisorsImage.j ∉ A₀ → (∀ γ ∈ A₀, IsDeterminedBy (divisorsImage.U γ) Z) →
      ∃ y : w.W.M.F, IsIntegerStepWithin y (matrixInProof_92 sc g) ∧ dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
        k * divisorsImage.singleIdentityLeD t A₀ - 2 * err ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix (OnePoint.infty : OnePoint L)) y (matrixInProof_92 sc g)
  hLogLePow_3 : ∀ u : 𝓞 L, (∀ v, divisorsImage.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : MixedSampleSpace → 𝓞 L, Loc V₀ → eventProbability (fun o => V₀ o ≠ divisorsImage.V none o + u * divisorsImage.V (some (.inr divisorsImage.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.saturatedFiltration.fiber ((((divisorsImage.τ • u : 𝓞 L)) : L), 1)).shiftByNegFirstMoment) (divisorsImage.matrixInProof_19.toNNReal • x) ≤
        g.β / sc.T ^ 9
  errInProof : ∀ x : w.W.M.F,
    w.SubmoduleZModCondition sc (divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ)) divisorsImage.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.saturatedFiltration.fiber (1, 0)).shiftByNegFirstMoment) (divisorsImage.matrixInProof_19.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.saturatedFiltration.fiber q).firstMoment| ≤ k * g.β / sc.T ^ 100

end ZeroFreeHalfPlane.Field.QuantitativeImpl
