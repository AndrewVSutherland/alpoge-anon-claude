module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
public import P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.LiftingModels.FinsuppSingleEqSubmoduleZMod
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ImageInjective
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_4
open ResidueGeometry IioEqRangeMapValEmbeddingUnivTheory SupportSingleSubsetIsDenseTheory

variable {p m : ℕ}

theorem subgroupZModEqLow (l : ℕ) : (hyp (1 : stableGLModPow p m) l ⊓ low p m (l + 1) : subringInProof_5 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, SupportedIUnionMemFrangeTheory.subgroupZModIff_2, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem submoduleSubfieldMemSubring_2 {l k : ℕ} (hk : l + 1 ≤ k) : (basisVec k : VectorModPow p m) ∈ hyp (1 : stableGLModPow p m) l := by
  rw [SupportedIUnionMemFrangeTheory.subgroupZModIff_2]
  simp [Finsupp.single_apply]
  omega

end PrimeNeZeroCondition_4

open ResidueGeometry IioEqRangeMapValEmbeddingUnivTheory SupportSingleSubsetIsDenseTheory PrimeNeZeroCondition_4 in
theorem lamSubmoduleSubfield : PrimeNeZeroCondition_4 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := isHomogeneousIdentity ι (basisVec l : VectorModPow p m)
  set I₀ := coordIndices (p ^ (m + 1)) ι l
  set B := boxSum (Finset.range l) fun k => S.co (gam U) lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m))
  have hConeLamIdentity := coneLam S ok.pf (submoduleZModSubmoduleSubfield (ι := ι) (m := m) l) lam
  have hSubmoduleMatrixEqSmul : DependsOn E ({elimBind p m ι l} : Finset MixedAlphabetIndex) := dependsOnSubmoduleSubfield (Finset.mem_singleton_self _)
  have addBound_13 := matrixConditionSpan_2 (fun k => coneLam S ok.pf (submoduleZModSubmoduleSubfield (ι := ι) (m := m) k) lam) l
  have hValuationSubringEqRangeStep := submoduleMatrixSubmoduleSize (ι := ι) S ok.pf (le_refl (low p m l))
  have union : coordIndices (p ^ (m + 1)) ι (l + 1) = {elimBind p m ι l} ∪ I₀ := by
    rw [rangeImageIdentity, Finset.union_comm]
    simp [imageInjective]
    rfl
  have disjointSpan : Disjoint ({elimBind p m ι l} : Finset MixedAlphabetIndex) I₀ := by
    simpa [imageInjective] using (disjointRangeImage (ι := ι) (p ^ (m + 1)) l).symm
  have hUnionEqCoeSubset : I₀ ⊆ coordIndices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have hInfLeRightIdentity := (hValuationSubringEqRangeStep.renamingZIdentity (dependsOnSubmoduleSize _)).mono hUnionEqCoeSubset
  have hAddBoundIdentity_2 := (addBound_13.2.renamingZIdentity (dependsOnSubmoduleSize _)).mono hUnionEqCoeSubset
  have hLtSuccSelfIdentity := (submoduleMatrixSubmoduleSize_2 (Nat.lt_succ_self l) hConeLamIdentity.2).renamingZIdentity (dependsOnSubmoduleSize _)
  have hSubmoduleMatrixIdentity_8 := (submoduleMatrix_3 (W := W) ⟨_, dependsOnSubmoduleSize I₀⟩).renamingZIdentity (dependsOnSubmoduleSize I₀) |>.mono hUnionEqCoeSubset
  have swap := (distIdentity_2 (indepSubmoduleSubfield (ι := ι) (m := m) l) matrixCondition_3 hConeLamIdentity.1 (by rw [xIdentity]; exact hConeLamIdentity.1)
    ((submoduleMatrixIsClosed _).1.zero) hConeLamIdentity.2 hValuationSubringEqRangeStep addBound_13.2).2.2
  rw [xIdentity, xIdentity] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l) =
      S.co (gam U) lam (m + 1) E ⊞₂ lam • negCoordinateFiltration W {elimBind p m ι l} := by
    rw [S.lamEqWittVector_2 ok (d := l + 1) fun k hk => submoduleSubfieldMemSubring_2 hk, subgroupZModEqLow, PrimePowerFiltrationSystem.spanRange_6,
      S.spanEqLam ok (Nat.lt_succ_self l), range,
      elimStepConditionEq hInfLeRightIdentity ((isClosedInProof _).1.box _ hLtSuccSelfIdentity _ hAddBoundIdentity_2), swap, wittVectorEqLam S ok.pf ok.le l,
      ← elimStepConditionEq hLtSuccSelfIdentity ((isClosedInProof _).1.smul lam _ hSubmoduleMatrixIdentity_8), ← boxIdentity, unionIdentity disjointSpan, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (isClosedInProof _).1.box _ (hConeLamIdentity.2.renamingZIdentity hSubmoduleMatrixEqSmul) _ ((isClosedInProof _).1.smul lam _ (UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition _))

end ArtinLSeries.WittLinearExtension.ModuleRealization
