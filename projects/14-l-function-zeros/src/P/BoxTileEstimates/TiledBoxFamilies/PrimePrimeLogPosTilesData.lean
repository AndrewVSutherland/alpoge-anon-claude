module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

structure PrimePrimeLogPosTilesData (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {Pl rInProof_4 σ : Type} [Fintype σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  oneLtHaveIMem : (q₀ : ℝ) ≤ sc.T
  logPos : l + L ≤ g.K
  expLeMul : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  of_applyInProof : ∀ α, MeasurableCondition m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.LamCondition (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i
  finsuppEqAdd : ArtinLSeriesCondition_5 e st
  posCardLe : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  hLe_4 : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  hPowBound_17 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  hLogBound_3 : ∀ α, Real.log (Q α) ≤ sc.T / 100
  tilesInProof : ArtinLSeriesCondition_2 e Q (H * (g.β * sc.T) ^ c) 1
  oneBound_4 : 1 ≤ H
  hLogLePow_5 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end ArtinLSeries.BoxTileEstimates
