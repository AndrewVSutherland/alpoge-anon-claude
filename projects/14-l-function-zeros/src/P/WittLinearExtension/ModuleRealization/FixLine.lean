module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.ResidueGeometry.GroupActionModules.Low
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_16

variable {p : ℕ} {m : ℕ} {s : stableGLModPow p m} {i : ℕ}

theorem equivIdentity_20 (hs : EquivSwapCondition s i) (l : ℕ) : ResidueGeometry.column s l = ResidueGeometry.column 1 (Equiv.swap 0 i l) := by
  simp only [ResidueGeometry.column, hs l]
  rfl

theorem equivSwapApplyLeftEq (hs : EquivSwapCondition s i) : s.1 (basisVec 0) = basisVec i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem unfoldEquivEq_2 (hs : EquivSwapCondition s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (equivIdentity_20 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [equivIdentity_20 hs, Equiv.swap_apply_self]

theorem mulOneUnfold [Fact p.Prime] (hs : EquivSwapCondition s i) {N : subringInProof_5 p m} (h : FinrankIdentityCondition 1 0 N) : FinrankIdentityCondition 1 i (valuationStrictBound s N) := by
  have existsMatrixFull := h.valuationStrictBound s
  rw [mul_one] at existsMatrixFull
  unfold FinrankIdentityCondition at existsMatrixFull ⊢
  rw [unfoldEquivEq_2 hs, equivIdentity_20 hs, Equiv.swap_apply_left] at existsMatrixFull
  exact existsMatrixFull

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem actIdentity_4 (g : stableGLModPow p m) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (x : Ω.F) :
    isHomogeneousInProof h (X.a g • x) = isHomogeneousInProof ((X.act.coneStep g).comp h) x :=
  L2Filtration.ext (funext fun _ => rfl)

theorem overInProof_12 (hs : EquivSwapCondition s i) {y : Ω.F} (hy : X.Over {N | FinrankIdentityCondition 1 0 N} y) :
    X.Over {N | FinrankIdentityCondition 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [actIdentity_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actIdentity_4, X.zModSubfieldEq s (FinrankIdentityCondition.inlInr_11 hN)]
  exact hn _ (mulOneUnfold hs hN)

end PrimeSubfieldCondition_16

open PrimeSubfieldCondition_16 in
theorem fixLine : PrimeSubfieldCondition_16 := by
  intro p _ m Ω κ X Λ s i v j hs hv0Impl hviImpl hvImpl hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hv0Impl hviImpl hvImpl hj hs
  refine ⟨fix ▸ overInProof_12 hs (Λ.overLine v j hv0Impl hvImpl hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.cNePow v j hv0Impl hvImpl hj)
  simp only [subgroupInProof_17.boxIdentity] at law
  rwa [fix, X.zModSubfieldEq s (.inl (submoduleFgSpanSingleton (basisVec 0) (m + 1 - j))),
    X.zModSubfieldEq s (.inl (Submodule.fg_span_singleton (basisVec 0 : VectorModPow p m))), spanIdentityImageSingletonEq, spanIdentity_21, Set.image_singleton,
    equivSwapApplyLeftEq hs] at law

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
