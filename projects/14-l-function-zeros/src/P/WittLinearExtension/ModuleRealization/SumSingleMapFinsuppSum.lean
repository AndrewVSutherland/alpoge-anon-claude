module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_14

variable {p m : ℕ}

theorem aIdentity_56 {g : stableGLModPow p m} {i : ℕ} {a : VectorModPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCondition g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hAlgebraMapNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • basisVec (p := p) (j := m) l := by simp [basisVec]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hAlgebraMapNeZero hli]

theorem spanIdentityImageSingletonEq {g : stableGLModPow p m} {i : ℕ} {a : VectorModPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCondition g i) (j : ℕ) :
    valuationStrictBound g (isHomogeneousMemAlgebraMap a j) = isHomogeneousMemAlgebraMap a j := by
  rw [valuationStrictBound, isHomogeneousMemAlgebraMap, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, aIdentity_56 h0 hi hg]

end PrimeSubfieldCondition_14

theorem inlInProof_23 : PrimeSubfieldCondition_14 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zModSubfieldEq g (Or.inl (submoduleFgSpanSingleton a j)), PrimeSubfieldCondition_14.spanIdentityImageSingletonEq h0 hi hg]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
