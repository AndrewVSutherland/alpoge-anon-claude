module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FEqSubMembership
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.CellIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
theorem TopComapBoundConstData.cellIff {J : Type} [Countable J] {x x' : J → L2Filtration L} (h : TopComapBoundConstData x x') :
    ∃ C : MeasurableSpaceMeasureFinCellData (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, PairingsCancelAt (x j) (x' j) S) → C.MeasurableSetCellCondition S :=
  ValBotCellTheory.cellIff h
theorem TopComapBoundConstData.strictMonoEqUniv {J : Type} [Fintype J] {x x' : J → L2Filtration L} (h : TopComapBoundConstData x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (subMembership : Lp ℝ 2 ν → L2Filtration L), Isometry subMembership ∧
      (∀ f g, subMembership (f + g) = subMembership f ⊞₂ subMembership g) ∧ (∀ (c : ℝ≥0) f, subMembership ((c : ℝ) • f) = c • subMembership f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ subMembership f = x j ∧ subMembership (-f) = x' j) ∧
      (∀ f, (subMembership f).rankMeasure = ν.map f) ∧
      ∀ S, (∀ j, PairingsCancelAt (x j) (x' j) S) → ∀ f, PairingsCancelAt (subMembership f) (subMembership (-f)) S := by
  obtain ⟨C, hc, hk⟩ := ValBotCellTheory.cellIff h
  refine ⟨C.ν, inferInstance, C.subMembership, C.isometrySubMembership, C.subMembershipIdentity, fun c f => C.subMembershipIdentity_2 c f,
    fun j => MeasurableSetIciMeasureRealComplTheory.fEqSubMembership C (measurable_pi_apply j) (hc j), C.subMembershipIdentity_6,
    fun S hS f => (C.sEqStep_2 S).1 (hk S hS) f⟩
theorem univLeAdd {J : Type} {x x' : J → L2Filtration L} (C : MeasurableSpaceMeasureFinCellData (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.subMembership f = x j ∧ C.subMembership (-f) = x' j :=
  MeasurableSetIciMeasureRealComplTheory.fEqSubMembership C (measurable_pi_apply j) (h j)
end L2Filtration

end ArithmeticProofFramework
