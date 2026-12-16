module

public import P.WittLinearExtension.ModuleRealization.LamSubmoduleCondition
public import P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.ResidueGeometry.FiltrationSystems.GramEqDet
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem finsuppSingleEqMvPolynomial_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    finsuppSingle_7 ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α) = mvPolynomialInProof_30 (basisVec (matrixInProof_57 σ α) : VectorModPow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSingle_7 mvPolynomialInProof_30
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, basisVec, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem submoduleSubfieldEqZero_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (basisVec (matrixInProof_57 σ α) : VectorModPow p m) 0 = 0 := by
  simp [matrixInProof_57]

private theorem submoduleSubfieldMatrix {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    SubgroupZModFinrankIdentityCondition (basisVec (matrixInProof_57 σ α) : VectorModPow p m) :=
  isUnitOneDFunLike (l := matrixInProof_57 σ α) (by simp)

private theorem gamIdentity_5 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (g : subgroupEquiv) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ) (isHomogeneousMemAlgebraMap a i) =
      S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity (Function.Embedding.refl ℕ) a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

theorem lamUnfold : LamSubmoduleCondition_10 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold actSpan PrimePowerFiltrationSystem.gramEqDet
  rw [ResidueGeometry.spanIdentity_2]
  refine ResidueGeometry.spanIdentity fun α _ => ?_
  rw [ResidueGeometry.spanIdentity_2]
  refine ResidueGeometry.spanIdentity fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, finsuppSingleEqMvPolynomial_2 m, R.Λ.int _ _ (submoduleSubfieldEqZero_4 m α) (submoduleSubfieldMatrix m α) hj,
    R.val _ (.inl (submoduleFgSpanSingleton _ _)), gamIdentity_5 S ok _ (submoduleSubfieldMatrix m α) hj, hC p m E hE α]

end ArtinLSeries.WittLinearExtension.ModuleRealization
