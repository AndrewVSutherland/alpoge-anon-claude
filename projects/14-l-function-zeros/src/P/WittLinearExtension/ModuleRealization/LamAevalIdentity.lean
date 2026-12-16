module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_17
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem gamIdentity_27 (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k) = S.G (gam U) (m + 1) k (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton _ k), S.wittVectorEqAdd ok.pf submoduleSubfield_7 hk]

theorem elimBindGam (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) k)) := by
  rw [gamIdentity_27 S ok ι i hk]
  exact ((S.eqvReflSubmoduleMatrix ok.pf hk).eqv.aevalEqU submoduleZModSubmoduleSubfield).renamingZIdentity (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))

end PrimeNeZeroCondition_17

theorem lamAevalIdentity : PrimeNeZeroCondition_17 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨PrimeNeZeroCondition_17.elimBindGam S ok ι i hk, ?_⟩
  rw [aevalIdentity_2, ← addEqSpan]
  exact PrimeNeZeroCondition_17.elimBindGam S ok ι i le_rfl

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
