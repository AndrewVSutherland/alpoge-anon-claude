module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.ResidueGeometry.GroupActionModules.TorEraseNe
public import P.ResidueGeometry.GroupActionModules.AevalIdentitySubmoduleSubfield
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

private theorem updateIdentity_15 (c s : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODConditionCarrier p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem evalDistinctBotLe {a : ℕ} (ha : a ≠ 0) {N : subringInProof_5 p m} (hN : N.FG) (h : N ≤ aevalIdentity_2 (basisVec 0)) :
    (X.nlImpl a).DifferentiableOnIccCondition (X.ζ N) := by
  have evalDistinct_2 := SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 (N := N) (N' := ⊥) (a := a)
    (h.trans (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at evalDistinct_2
  exact X.powBoundInProof_24 (.inl hN) evalDistinct_2

private theorem overTor {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) {y : Ω.F} (hy : X.Over {N | FinrankIdentityCondition 1 0 N} y) :
    X.Over {N | FinrankIdentityCondition 1 0 N} (subgroupSub ((X.nlImpl a).tor p D r) • y) := by
  refine SubfieldActSubgroupZModModulesData.Over.mvPolynomialIdentity ?_ hy
  rw [MatrixZModCondition.torEqPow]
  refine SubfieldActSubgroupZModModulesData.SubfieldIsHomogeneousCondition.instMulIdentityCard ?_ ?_ _
  · rw [X.aevalIdentityIdentity_2]
    exact SubfieldActSubgroupZModModulesData.Over.zeta (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentitySubmoduleSubfield ha).1
  · rw [X.submoduleIdentityPowBoundEq]
    exact SubfieldActSubgroupZModModulesData.Over.zeta (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentitySubmoduleSubfield ha).2

theorem limCancel : PrimeSubfieldCondition_13 := by
  intro lim cancel limCancel_2 p _ m Ω κ X O a t v j y ha hv0Impl hj ⟨hy, hmodImpl⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hMonoIdentity_7 : ∀ D, subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j)) =
      X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j)) := fun D =>
    DisjointEraseApplyTheory.torEqY (evalDistinctBotLe ha (submoduleFgSpanSingleton _ _) (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound_2 _ _)) D _
  have starStarMulEq : ∀ D, subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • X.ζ (aevalIdentity_2 (basisVec 0)) = X.ζ (aevalIdentity_2 (basisVec 0)) := fun D =>
    DisjointEraseApplyTheory.torEqY (evalDistinctBotLe ha (Submodule.fg_span_singleton _) le_rfl) D _
  have existsMatrixFull : ∀ D, (subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0)) =
      subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0)) := by
    intro D
    calc _ = subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) •
          ((y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))) := by
          rw [subgroupInProof_17.boxIdentity, subgroupInProof_17.boxIdentity, hMonoIdentity_7, starStarMulEq]
      _ = _ := by rw [hmodImpl, subgroupInProof_17.boxIdentity, starStarMulEq]
  have h0 : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0Impl]
  obtain ⟨c, hc⟩ := O.submoduleLeSum a t _ ha h0
  rw [updateIdentity_15] at hc
  have tendstoGtEval : ∀ᶠ D in atTop, CondSuccCondition ((subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂
      X.ζ (aevalIdentity_2 (basisVec 0))) (O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) ⊞₂
      X.ζ (aevalIdentity_2 (basisVec 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [existsMatrixFull]
    refine (hD.box (CondSuccCondition.reflImpl _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hFactorialIdentity⟩ := eventually_atTop.1 tendstoGtEval
  have rangeBound_2 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, CondSuccCondition (subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y)
      (subgroupSub ((X.nlImpl a).tor p D' (adjoinRoot D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (overTor ha D _ hy) (overTor ha D' _ hy) ?_
    refine ((hFactorialIdentity D hD).trans (hFactorialIdentity D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 rangeBound_2
  refine ⟨y', ⟨limCancel_2 p m Ω κ X _ _ y' (fun D => overTor ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendstoGtEval⟩
  simpa using (hD.box (CondSuccCondition.reflImpl (X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) le_rfl)).box (CondSuccCondition.reflImpl (X.ζ (aevalIdentity_2 (basisVec 0))) le_rfl)

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
