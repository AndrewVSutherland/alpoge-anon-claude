module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def ArithmeticSearchHeightsCondition (sc : UltrafilterTendstoAtTopRepData) (τ' : ℝ) (y : FamImpl w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → sc.ω.EvalGtNcardCondition e fun P =>
    ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      (∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.reduceFiltration P (y.Y X)) ((w.core P).evalEqZero_2 (yp P E)) ≤ e

def rangeIndicator_2 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.tendstoGtElimDistinct i).indicator 1 μ else 0

def rangeIndicator_3 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.tendstoGtElimDistinct i).indicator 1 μ
    else 0

def filterIndicator (g : TendstoFinsetSumCondition) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.tendstoGtElimDistinct i).indicator 1 μ

end ArtinLSeries.FullImpl
