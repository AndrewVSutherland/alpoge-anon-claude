module
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import P.Framework.PointHyperplaneModels.SL2Representations.DistCondition

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem zModEqOnePoint : onePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [onePointEmbedding]
omit [CharP K p] [IsAlgClosed K] in
theorem evalIdentity_34 : onePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [onePointEmbedding]
omit [CharP K p] [IsAlgClosed K] in
theorem onePointIdentity_4 : onePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [onePointEmbedding]

variable {L : OnePoint K → OneCoordFiltration M}

open Classical in
theorem onePointEqPow (hL : OnePointTopPlaceData p L) (e : ℕ) :
    frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (onePointEmbedding p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, zModEqOnePoint, evalIdentity_34, onePointIdentity_4]
  have h := powIdentity_16 p L (onePointEmbedding p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(inftyMapPow p e _).1, hN, hL.placeInProof, evalIdentity_34] at h
  exact h

theorem distBound_21 (hL : OnePointTopPlaceData p L) (e : ℕ) (T : ComplIsComplStepRevData M) : dist (T.valuationLePow_3.saturatedFiltration.fiber (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → OneCoordFiltration M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have hSLeUniv : frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.valuationLePow_3.saturatedFiltration.fiber (1, 1) := by
    refine singleLeSumZeroLeEq p _ z _ T.valuationLePow_3 ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [ComplIsComplStepRevData.valuationLePow_3, ComplIsComplStepRevData.rangeBound, Data.natDegreeNeEval, homogeneousCoords]
    · intro v
      fin_cases v <;> simp [ComplIsComplStepRevData.valuationLePow_3, z]
  rw [← hSLeUniv, ← onePointEqPow p hL e]
  refine (distBound_8 p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    onePointEqPow p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
