module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.FinitePlaceLeInfinitePlace
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.LogHeightLeFinrank
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Approx

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) K]

theorem ComputableIrreducibleCondition.sumIdentity_158 (P : ComputableIrreducibleCondition p M) :
    P.AddSubmonoidIsFormCondition.firstMoment = P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment := by
  exact CoeffConditionEvalEvalCondition.sumIdentity_158 P P.onePointInfty_5
theorem ComputableIrreducibleCondition.sumIdentity_128 (P : ComputableIrreducibleCondition p M) : ∑ j, (P.onePointOnePoint j).firstMoment + ∑ a, ∑ b, (P.onePointInfty_2 a b).firstMoment =
    (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) := by
  exact CoeffConditionEvalEvalCondition.sumIdentity_128 P
theorem ComputableIrreducibleCondition.countImpl (P : ComputableIrreducibleCondition p M) : ∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
    p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2) ≤ radius P.AddSubmonoidIsFormCondition ^ 2 := by
  obtain ⟨n, hl, hu⟩ := (P.finitePlaceLeInfinitePlace.and P.logHeightLeFinrank_3).exists
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    simpa using CoeffConditionEvalEvalCondition.onePointEqAdd_5 (p := p) (1 : ℝ)
  have key := hl.trans hu
  simp only [onePoint_11, onePoint_10, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, hc] at key
  linear_combination 2 * key + (2 * n + 3 - 2 * (p ^ 2 + p + 1) * P.c.R : ℝ) * P.sumIdentity_158 +
    (2 * (p + 1) * P.c.R - 1 : ℝ) * P.sumIdentity_128
variable [CharP K p] [PerfectRing K p]
theorem finsuppEqAdd (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let valuationBound_151 : M.F := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 +
        ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
        p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2) ≤
      radius (frobeniusLimit p (onePoint_7 p K)
              (onePoint_6 p fun j => (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)).subInProof_12 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • valuationBound_151) ^ 2 := by
  exact CoeffConditionEvalEvalCondition.lhsLeRhs ComputableIrreducibleCondition.countImpl ComputableIrreducibleCondition.onePointInfty_5 f c z s
end ArithmeticProofFramework.ResidueGeometry
