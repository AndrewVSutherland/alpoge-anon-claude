module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.ResidueGeometry.GroupActionModules.Low
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_11

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsuppSumSmulIndexEq (g : stableGLModPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial g (c • v) = c • sumMvPolynomial g v := by
  unfold sumMvPolynomial
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvPolynomialInProof_30 (g.1 (basisVec l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem submoduleSubfieldIdentity_5 (g : stableGLModPow p m) (hg : g.1 (basisVec 0) = basisVec 0) (k : ℕ) : valuationStrictBound g (isHomogeneousMemAlgebraMap (basisVec 0) k) = isHomogeneousMemAlgebraMap (basisVec 0) k := by
  rw [spanIdentityImageSingletonEq, hg]

theorem aevalIdentityIdentity_50 (g : stableGLModPow p m) (hg : g.1 (basisVec 0) = basisVec 0) : valuationStrictBound g (aevalIdentity_2 (basisVec 0 : VectorModPow p m)) = aevalIdentity_2 (basisVec 0) := by
  rw [aevalIdentity_2, spanIdentity_21, Set.image_singleton, hg]

theorem hypEqMulIdentity {g : stableGLModPow p m} (hg : g.1 (basisVec 0) = basisVec 0) (hh : valuationStrictBound g (hyp 1 0) = hyp 1 0) {N : subringInProof_5 p m}
    (h : FinrankIdentityCondition 1 0 N) : FinrankIdentityCondition 1 0 (valuationStrictBound g N) := by
  have existsMatrixFull := h.valuationStrictBound g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mulIdentity_72, hh]
  unfold FinrankIdentityCondition at existsMatrixFull ⊢
  rw [hyp_eq] at existsMatrixFull
  simp only [ResidueGeometry.column, mul_one, hg] at existsMatrixFull
  exact existsMatrixFull

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem actIdentity_4 (g : stableGLModPow p m) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (x : Ω.F) :
    isHomogeneousInProof h (X.a g • x) = isHomogeneousInProof ((X.act.coneStep g).comp h) x :=
  L2Filtration.ext (funext fun _ => rfl)

theorem overInProof_13 {g : stableGLModPow p m} (hg : g.1 (basisVec 0) = basisVec 0) (hh : valuationStrictBound g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | FinrankIdentityCondition 1 0 N} y) : X.Over {N | FinrankIdentityCondition 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [actIdentity_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actIdentity_4, X.zModSubfieldEq g (FinrankIdentityCondition.inlInr_11 hN)]
  exact hn _ (hypEqMulIdentity hg hh hN)

end PrimeSubfieldCondition_11

open PrimeSubfieldCondition_11 in
theorem overLineLaw : PrimeSubfieldCondition_11 := by
  intro p _ m Ω κ X O g v j y hvImpl hg hh hy
  obtain ⟨overLine, law⟩ := hy
  refine ⟨overInProof_13 hg hh overLine, ?_⟩
  have off : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, hvImpl, _root_.smul_zero]
  have isHomogeneousDvdCastRingHom := X.zModSubfieldEq g (.inl (submoduleFgSpanSingleton (basisVec 0) (m + 1 - j)))
  have logDetEqMax := X.zModSubfieldEq g (.inl (Submodule.fg_span_singleton (basisVec 0 : VectorModPow p m)))
  rw [submoduleSubfieldIdentity_5 g hg] at isHomogeneousDvdCastRingHom
  rw [aevalIdentityIdentity_50 g hg] at logDetEqMax
  rw [← finsuppSumSmulIndexEq, ← O.move g _ off hg hh, ← isHomogeneousDvdCastRingHom, ← logDetEqMax, ← subgroupInProof_17.boxIdentity, ← subgroupInProof_17.boxIdentity, ← subgroupInProof_17.boxIdentity, law]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
