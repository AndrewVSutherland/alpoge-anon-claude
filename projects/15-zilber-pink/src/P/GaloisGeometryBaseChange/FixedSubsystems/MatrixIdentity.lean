module
public import P.GaloisGeometryBaseChange.FixedSubsystems.SubCondition
public import P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace IntegralFinsetSumTopInfEqTheory
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem matrixIdentity_300 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubFixedNeBotHiiData k A) (x : h.W.M.F) :
    ∑ j, conePairing x (L2Filtration.ofLatticeElement (A j)) = x.firstMoment := by
  have hj : ∀ j, conePairing x (L2Filtration.ofLatticeElement (A j)) =
      ∫ a, (ArithmeticProofFramework.RealValuedLattice.val (A j ⊓ x.step a) - if a ≤ 0 then ArithmeticProofFramework.RealValuedLattice.val (A j) else 0) := by
    intro j
    rw [RadialMetricAction.matrixIdentity]
    exact ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory.stepIdentity_3 (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory.integrableGtStep (A j) x)]
  rw [← ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory.topIdentity_3 x, ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory.stepIdentity_3]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, ArithmeticProofFramework.RealValuedLattice.val (A j ⊓ x.step a) = ArithmeticProofFramework.RealValuedLattice.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [FiniteMassSubmoduleSystem.subCardEq, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, ArithmeticProofFramework.RealValuedLattice.val (A j) = ArithmeticProofFramework.RealValuedLattice.val (⊤ : h.W.M.Sub Unit) := by
    simp only [FiniteMassSubmoduleSystem.subCardEq]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end IntegralFinsetSumTopInfEqTheory

end ZeroFreeHalfPlane.Field
