module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.ResidueGeometry.GroupActionModules.Low
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel)

namespace PrimeNeZeroCondition_27

theorem xEqY_2 {L : Type} [CompleteRankLattice L] {x y : L2Filtration L} (h : CondSuccCondition x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end PrimeNeZeroCondition_27

theorem lamComapBound : PrimeNeZeroCondition_27 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk comapBound h
  obtain ⟨o₁, hValueEqZero_2, -, hBoxIdentity, hLeRefl⟩ := S.submoduleSubfieldBound (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, stepInProof_3, -, hLamIdentity_9, -⟩ := S.submoduleSubfieldBound (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) j) = S.G (gam U) (m + 1) j (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) :=
    fun j hj => (S.lamEqWittVector (submoduleFgSpanSingleton _ _)).trans (S.wittVectorEqAdd ok.pf submoduleSubfield_7 hj)
  have hEqvReflIdentity : ∀ j ≤ m + 1, ResidueGeometry.RenamingDisjointCondition {elimBind p m ι i} (S.G (gam U) (m + 1) j (isHomogeneousIdentity ι (basisVec i : VectorModPow p m))) := by
    intro j hj
    have := ((S.eqvReflSubmoduleMatrix ok.pf hj).eqv.aevalEqU (submoduleZModSubmoduleSubfield (ι := ι) (l := i))).on elimBindSubmoduleSubfield.ge
    simpa [ResidueGeometry.FamElimInrDepNilData.subringInProof_3, ResidueGeometry.FamElimInrDepNilData.cardLeMul] using this
  have top : S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec i : VectorModPow p m)) = S.G (gam U) (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) :=
    (congrArg _ (addEqSpan _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : MatrixZModCondition W.M := ⟨_, o₁, hValueEqZero_2⟩
  let n₂ : MatrixZModCondition W.M := ⟨_, o₂, stepInProof_3⟩
  obtain ⟨x₁, y₁⟩ := comapBound n₁ (hEqvReflIdentity _ le_rfl) hBoxIdentity
  obtain ⟨x₂, y₂⟩ := comapBound n₂ (hEqvReflIdentity _ hk) hLamIdentity_9
  have base : CondSuccCondition (x ⊞₂ S.G (gam U) (m + 1) k (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) ⊞₂ S.G (gam U) (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec i)))
      (y ⊞₂ S.G (gam U) (m + 1) k (isHomogeneousIdentity ι (basisVec i : VectorModPow p m)) ⊞₂ S.G (gam U) (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec i))) 0 := by
    rw [h]
    exact CondSuccCondition.reflImpl _ le_rfl
  have liftBound := CondSuccCondition.equivEqZero hValueEqZero_2 (hValueEqZero_2.stepInProof x₁ (hLeRefl k hk)) (hValueEqZero_2.stepInProof y₁ (hLeRefl k hk)) base
  exact PrimeNeZeroCondition_27.xEqY_2 (liftBound.equivEqZero stepInProof_3 x₂ y₂)

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
