module

public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsSub
public import P.Framework.PointHyperplaneModels.SL2Representations.SubBound
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsStab
public import P.Framework.PointHyperplaneModels.SL2Representations.RangeConditionGt
import P.Framework.PointHyperplaneModels.SL2Representations.RangeBound
import P.Framework.PointHyperplaneModels.SL2Representations.FibrePar

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem OnePointTopPlaceData.stepLePow {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L)
    (j : ℕ) : ∃ S : SpecialLinearGroupSubalgebraEndOne M, (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter (onePointEmbedding p s)) (L (onePointEmbedding p s)) ≤ 3 / 2 * √M.mass / p ^ j :=
  OnePointFlagTheory.stepLePow p hL ha j

private theorem oneLtOut {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) :
    OnePointFlagTheory.OnePointFibreZModFibreData p L {y | OnePointInftyCondition L y} := by
  refine OnePointFlagTheory.OnePointFibreZModFibreData.algebraMapIdentity_20 fun ε hε => ?_
  have lim : Tendsto (fun j : ℕ => (3 / 2 * √M.mass / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, intermediateFieldAlgebraicNumbers, isOpenMemTarget⟩ := OnePointTopPlaceData.stepLePow p hL ha j
  have isWeightedHomogeneousIffFilter : OnePointFlagTheory.OnePointFibreZModFibreData p S.isWeightedHomogeneousIffFilter {y | OnePointInftyCondition L y} := ⟨fun C y hy ω w hw s =>
    S.rangeConditionGt p C y (fun v hvImpl => intermediateFieldAlgebraicNumbers _ (hy v hvImpl)) ω w hw s, fun y hy _ _ ne =>
    have h := (onePointEmbedding p).injective.ne ne
    (S.valuationSub h).iffStepAddComm.1 fun a => S.matrixIdentityStab (intermediateFieldAlgebraicNumbers y hy a) h⟩
  exact (isWeightedHomogeneousIffFilter.smulSmulMulInv j).approx fun s => (isOpenMemTarget s).trans hj

theorem hLMonoFibreGt (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → OneCoordFiltration M) (hy : ∀ v ∈ C, OnePointInftyCondition L (y (onePointEmbedding p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v)
    (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) := by
  refine (OnePointFlagTheory.OnePointFibreZModFibreData.algebraMapIdentity_20 (Y := {y | OnePointInftyCondition L y}) fun ε hε => ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', isOpenMemTarget, comapBoundZeroLeOneLe⟩ := OnePointTopPlaceData.existsSub_4 p hM hL hε
  refine OnePointFlagTheory.IsHomogeneousSubalgebraCondition.appOnePoint_2 (φ := φ) (hφ := hφ) <|
    ((oneLtOut p hL' ha').mono ?_).approx isOpenMemTarget
  rintro _ ⟨y, hy, rfl⟩; exact comapBoundZeroLeOneLe y hy

end ArithmeticProofFramework.ResidueGeometry
