module

public import P.GaloisReductionEstimates.RationalBoxSums.ArtinLSeriesFilter
public import P.WittLinearExtension.TeichmullerFibres.SubfieldIdealInclusion

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

def SubringValuationCondition (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : SpecAlgebraicClosureCarrier) : Prop :=
  IsCoprime f g ∧ 1 ≤ maxNatDegree f g ∧
    (∀ v, e v ≠ 0 → onePointSubfield_5 f g (onePointEmbedding p (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v))) = onePointEmbedding p (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) ∧
      e v ≤ vAddElimVAdd f g (onePointEmbedding p (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)))) ∧
    onePointEmbedding (K := PrimeFieldClosure p) p (t.idealInclusion p) = onePointSubfield_5 f g (onePointEmbedding p (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))

def indicatorMin_2 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def indicatorToNNReal_3 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory
