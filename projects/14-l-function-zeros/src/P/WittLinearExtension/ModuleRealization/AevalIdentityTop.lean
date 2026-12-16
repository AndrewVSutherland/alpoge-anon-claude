module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.ResidueGeometry.GroupActionModules.AevalIdentitySubmoduleSubfield
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow
public import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_17

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem finsuppSingle_24 {N : subringInProof_5 p m} (h : FinrankIdentityCondition 1 0 N) : ConstantHAbcStatementCondition (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 (N' := ⊥) le bot_le 1
  · have line : aevalIdentity_2 (basisVec 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ aevalIdentity_2 (basisVec 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (SpanSingletonEqRangeMapComapEqSelfTheory.isComplAevalIdentity (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 inf_le_left le_rfl 1

theorem comapBoundSubmoduleSystem {x : Ω.F} (hx : X.Over {N | FinrankIdentityCondition 1 0 N} x) : (X.nlImpl 0).DifferentiableOnIccCondition x := by
  have comapBound := hx Ω (SubmoduleSystem.Hom.idImpl Ω.toSubmoduleSystem) (FiniteMassSubmoduleSystem.SubAppCondition.idImpl Ω) (X.nlImpl 0) fun N hN =>
    X.powBoundInProof_24 hN.inlInr_11 (finsuppSingle_24 hN)
  have statement_eq_proof_type : isHomogeneousInProof (FiniteMassSubmoduleSystem.SubAppCondition.idImpl Ω) x = x := L2Filtration.ext rfl
  rwa [statement_eq_proof_type] at comapBound

theorem evalDistinctBotLe_2 (k : ℕ) : (X.nlImpl 0).DifferentiableOnIccCondition (X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) k)) := by
  have evalDistinct_2 := SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 (p := p) (m := m) (N := ⊥) bot_le (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound_2 (basisVec 0) k) 1
  rw [bot_sup_eq] at evalDistinct_2
  exact X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) evalDistinct_2

end PrimeSubfieldCondition_17

open PrimeSubfieldCondition_17 in
theorem aevalIdentityTop : PrimeSubfieldCondition_17 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : L2Filtration.IsOpposite (X.ζ (aevalIdentity_2 (basisVec 0))) (X.nlImpl 0).totalDegreeIffEval := X.aevalIdentityIdentity_2 0 ▸ (X.nlImpl 0).topInProof
  have topInProof_12 := (X.nlImpl 0).topInProof.stepInProof (comapBoundSubmoduleSystem hx) (evalDistinctBotLe_2 k)
  have topInProof_13 := (X.nlImpl 0).topInProof.stepInProof (comapBoundSubmoduleSystem hy) (evalDistinctBotLe_2 k)
  rw [X.aevalIdentityIdentity_2 0] at topInProof_12 topInProof_13
  have isOpenMemTarget := h.equivEqZero hz topInProof_12 topInProof_13
  have sup : (⊥ : subringInProof_5 p m) ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 0) k = isHomogeneousMemAlgebraMap (basisVec 0) k := bot_sup_eq _
  rw [← sup] at isOpenMemTarget
  have hSubmoduleIdentity_29 := SubfieldActSubgroupZModModulesData.hNTop (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy isOpenMemTarget
  simpa [X.bGt.bot, boxEqTop] using hSubmoduleIdentity_29

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
