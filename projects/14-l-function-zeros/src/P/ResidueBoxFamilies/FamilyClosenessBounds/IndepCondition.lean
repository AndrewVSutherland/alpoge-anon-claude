module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure IndepCondition (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (grImpl : TendstoFinsetSumCondition) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  lamLeExp : lam ≤ 1
  subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc
  logBound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  of_applyInProof : ZeroFreeHalfPlane.MeasurableCondition sc.n p ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n g ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n g' ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n top
  tiles : grImpl.LamCondition p ∧ grImpl.LamCondition g ∧ grImpl.LamCondition g' ∧ grImpl.LamCondition top
  mulVecMulVecMulVecSmulMem : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  hEqInProof_28 : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  hTopIdentity_2 : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  subalgebraBound_2 : ∀ j μ, g j μ ≤ g' j μ
  submoduleBound_27 : ∀ j μ, p j μ ≤ lam
  submoduleEqMulVecLin : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  logInProof_10 : ∀ (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition sc.n a → grImpl.LamCondition a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q a)) ∧
      (∃ ζ : NeZeroFamZModCellData w sc q a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc q' a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  inrInProof : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
