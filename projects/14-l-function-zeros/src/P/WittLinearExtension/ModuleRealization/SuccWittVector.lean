module

public import P.WittLinearExtension.ModuleRealization.PrimeSubfieldCondition
public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem succWittVector : PrimeSubfieldCondition_4 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end ArtinLSeries.WittLinearExtension.ModuleRealization
