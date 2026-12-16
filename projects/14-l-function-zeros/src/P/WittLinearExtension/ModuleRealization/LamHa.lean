module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem gamIdentity_26 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : SubringLamCondition p (gam U) lam) (ι : ℕ ↪ ℕ) (h : subgroupEquiv) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a j) = S.G (gam U) (m + 1) j (moveVar h (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a j), S.wittVectorEqAdd ok.pf ha hj, (S.eqvReflSubmoduleMatrix ok.pf hj).eqv h _ (lowDependsOn ha)]

theorem lamHa : PrimeNeZeroCondition_45 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hvImpl
  rw [gamIdentity_26 S ok ι h ha hj, hvImpl]
  exact ((one_smul _ _).symm.trans (gamIdentity_26 S ok ι 1 ha' hj)).symm

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
