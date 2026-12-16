module

public import P.WittLinearExtension.ModuleRealization.LamZModCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.ResidueGeometry.GroupActionModules.Low
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_6

theorem spanInProof_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (N : MatrixZModCondition M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableOnIccCondition (u α)) : N.DifferentiableOnIccCondition (ResidueGeometry.boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableOnIccCondition (u α)) → N.DifferentiableOnIccCondition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topInProof.smulStep N.topInProof.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topInProof.stepInProof (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem finsuppSingle_23 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    ConstantHAbcStatementCondition (Finsupp.single a 1) (isHomogeneousMemAlgebraMap (basisVec c : VectorModPow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => isHomogeneousMemAlgebraMap (basisVec c : VectorModPow p m) i ⊓ subringInProof_44 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Dg : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : SubringLamCondition p (gam U) lam)
include ok

private theorem gamIdentity_5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) = S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

end LamSubmoduleCondition_6

open LamSubmoduleCondition_6 in
theorem lamSpan : LamSubmoduleCondition_6 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hAevalIdentity_4 a
  refine spanInProof_4 _ _ _ fun k _ => spanInProof_4 _ _ _ fun j _ => (factorialMatrixMatrix R h g (matrixInProof_57 A l)).topInProof.smulStep ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (gam U) (m + 1) ((j : ℕ) + 1) (Z k) = FiniteMassSubmoduleSystem.mapFiltration _ ((R.hφ.comp (W.rank_act h)) Unit)
      (R.X.act.linearMapIff g (R.X.ζ (isHomogeneousMemAlgebraMap (basisVec (matrixInProof_57 A k)) ((j : ℕ) + 1)))) := by
    rw [← hAevalIdentity_4 k, ← gamIdentity_5 S ok _ h (finrankIdentity_4 g _) hj, ← R.val _ (.inl (submoduleFgSpanSingleton _ _)),
      R.X.zMod_5 g _ (.inl (submoduleFgSpanSingleton _ _)), spanIdentityImageSingletonEq]
    rfl
  rw [e]
  refine (ResidueGeometry.coneInProof_4 _ _).2 ((ResidueGeometry.coneInProof_4 _ _).2 ?_)
  exact R.X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) (finsuppSingle_23 _ _ _)

end ArtinLSeries.WittLinearExtension.ModuleRealization
