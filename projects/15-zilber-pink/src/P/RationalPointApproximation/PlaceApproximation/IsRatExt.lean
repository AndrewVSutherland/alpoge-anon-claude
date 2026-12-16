module
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.FiniteMassSystems.MonotoneIdIInfCongr
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem matrixIdentity_7 : totalRank (h.W.M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass

theorem subInProof_144 : h.W.IsStepGenerated (⊤ : h.W.M.Sub Unit) := SubmoduleSystem.GeneratedBy.gen h.W.subMembership_2

theorem subInProof_150 : h.W.IsStepGenerated (⊥ : h.W.M.Sub Unit) := SubmoduleSystem.GeneratedBy.bot Unit

theorem insertSubset_2 (hy : h.RangeStepCondition y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.RangeStepCondition w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact subInProof_144 h
    · rw [e]; exact subInProof_150 h
    · rw [← e]; exact hy.2 b

theorem evalEqZero_20 : h.RangeStepCondition (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [L2Filtration.stepEqBot]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [L2Filtration.stepEqBot]; split_ifs
    · exact subInProof_144 h
    · exact subInProof_150 h

theorem integrableGtStep_7 (hy : h.RangeStepCondition y) : Integrable fun a => h.onePoint (y.step a) := by
  exact L2Filtration.integrableGtStep_3 hy.1 (fun S => h.onePoint S) h.subEqZero_8 h.subEqZero_7

theorem heightNonneg (hy : h.RangeStepCondition y) : 0 ≤ h.heightImpl y := by
  unfold Ext.heightImpl
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.valueNonpos_2 _ (hy.2 a)

theorem valueEqZero_65 : h.heightImpl 0 = 0 := by
  have e : ∀ a, h.onePoint ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [L2Filtration.stepEqBot]; split_ifs
    · exact h.subEqZero_7
    · exact h.subEqZero_8
  simp [Ext.heightImpl, e]

theorem heightIdentity_2 (g : renamingGroup MixedAlphabetIndex) (hy : h.RangeStepCondition y) : h.heightImpl (h.W.actFiltration g y) = h.heightImpl y := by
  unfold Ext.heightImpl
  congr 2
  funext a
  rw [h.W.stepEqAct]
  exact h.actIdentity_10 g _ (hy.2 a)

theorem heightIdentity_4 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.heightImpl ((ξ • y).shift c) = ξ * h.heightImpl y := by
  unfold Ext.heightImpl
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.onePoint ((((0 : ℝ≥0) • y).shift c).step a) = 0 := fun a => by
      rw [L2Filtration.natAbsEqStep, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqConst, ← L2Filtration.constIdentity_2, L2Filtration.stepEqBot]; split_ifs
      · exact h.subEqZero_7
      · exact h.subEqZero_8
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.onePoint (((ξ • y).shift c).step a) = h.onePoint (y.step ((a - c) / ξ)) := fun a => by
      rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.onePoint (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.onePoint (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem isRatInProof_3 (g : renamingGroup MixedAlphabetIndex) (hy : h.RangeStepCondition y) : h.RangeStepCondition (h.W.actFiltration g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.stepEqAct g y a).symm⟩
  · rw [h.W.stepEqAct]; exact (hy.2 a).arithmeticActionImpl g

theorem natAbsInProof_4 (ξ : ℝ≥0) (c : ℝ) (hy : h.RangeStepCondition y) : h.RangeStepCondition ((ξ • y).shift c) := by
  refine insertSubset_2 h hy fun a => ?_
  rw [L2Filtration.natAbsEqStep]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqConst, ← L2Filtration.constIdentity_2, L2Filtration.stepEqBot]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [L2Filtration.stepBoundInProof hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem inlBound_3 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.RangeStepCondition y) : h.RangeStepCondition (y.discretize δ θ hδ) := by
  refine insertSubset_2 h hy fun a => ?_
  rw [L2Filtration.inlBoundEqStep]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem isRatInProof_7 (a : ℝ≥0) (hy : h.RangeStepCondition y) : h.RangeStepCondition (y.truncate a) := by
  refine insertSubset_2 h hy fun b => ?_
  rw [L2Filtration.stepIdentity]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem piFiniteIccLe (hy : h.RangeStepCondition y) (hz : h.RangeStepCondition z) : h.RangeStepCondition (y ⊞₂ z) := by
  exact ⟨L2Filtration.rangeStep_4 hy.1 hz.1, L2Filtration.stepMembership (𝒟 := {U | h.W.IsStepGenerated U})
    (fun s hs hsub => FiniteMassSubmoduleSystem.submoduleSystemSSup hs hsub) (fun s hs hsub => FiniteMassSubmoduleSystem.submoduleSystemSInf hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem heightBound_5 (hy : h.RangeStepCondition y) (a : ℝ≥0) : h.heightImpl (y.truncate a) ≤ h.heightImpl y := by
  unfold Ext.heightImpl
  rw [neg_le_neg_iff]
  refine integral_mono (integrableGtStep_7 h hy) (integrableGtStep_7 h (isRatInProof_7 h a hy)) fun b => ?_
  simp only [L2Filtration.stepIdentity]
  split_ifs
  · rw [h.subEqZero_7]; exact h.valueNonpos_2 _ (hy.2 b)
  · exact le_rfl
  · rw [h.subEqZero_8]; exact h.valueNonpos_2 _ (hy.2 b)

theorem mulIdentity_24 (hy : h.RangeStepCondition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.heightImpl (y.discretize δ θ hδ) ≤ h.heightImpl y := by
  obtain ⟨θ, hθ, hle⟩ := L2Filtration.inlBoundLeStep hy.1 hδ (fun S => -h.onePoint S) (by simp [h.subEqZero_8])
    (by simp [h.subEqZero_7]) (fun a => neg_nonneg.2 (h.valueNonpos_2 _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.heightImpl, integral_neg, neg_le_neg_iff] using hle

theorem heightIdentity_10 (c : ℝ) (y : h.W.M.F) : h.heightImpl (y.shift c) = h.heightImpl y := by
  simpa using heightIdentity_4 h 1 c y

theorem natAbsInProof_8 (c : ℝ) (hy : h.RangeStepCondition y) : h.RangeStepCondition (y.shift c) := by
  simpa using natAbsInProof_4 h 1 c hy

theorem stepCondition_9 (g : renamingGroup MixedAlphabetIndex) {R : ℝ} (hy : StepCondition y R) : StepCondition (h.W.actFiltration g y) R := by
  refine ⟨by rw [h.W.stepEqAct, hy.1]; simp, fun a ha => by rw [h.W.stepEqAct, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem aevalIff : h.IsRat 0 0 0 := by
  refine ⟨evalEqZero_20 h, L2Filtration.valueEqZero_6, ⟨by simp [L2Filtration.stepEqBot], fun a ha => ?_⟩, (valueEqZero_65 h).le⟩
  rw [L2Filtration.stepEqBot, if_neg (not_le.2 ha)]

theorem valuationStrictBound (hr : h.IsRat y R B) (g : renamingGroup MixedAlphabetIndex) : h.IsRat (h.W.actFiltration g y) R B := by
  refine ⟨isRatInProof_3 h g hr.fin, ?_, stepCondition_9 h g hr.range, ?_⟩
  · rw [h.W.subgroupEquivMatrixEq]; exact hr.mean
  · rw [heightIdentity_2 h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using natAbsInProof_4 h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [L2Filtration.mulIdentity_2, hr.mean, mul_zero]
  · have e := heightIdentity_4 h c 0 y
    rw [L2Filtration.natAbsEqX] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem isMaximalIffAlgebraMap (hy : h.RangeStepCondition y) (hR : StepCondition y R) : h.IsRat y.shiftByNegFirstMoment (R + |y.firstMoment|) (h.heightImpl y) := by
  have hr := hR.natAbsInProof (-y.firstMoment)
  rw [abs_neg] at hr
  exact ⟨natAbsInProof_8 h _ hy, L2Filtration.valueEqZero_13 (matrixIdentity_7 h) y, hr, (heightIdentity_10 h _ y).le⟩

theorem inlConditionLeDist (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.truncate a).shiftByNegFirstMoment (a + |(y.truncate a).firstMoment|) B := by
  exact mono (isMaximalIffAlgebraMap (isRatInProof_7 h a hr.fin) (stepCondition_2 a y)) le_rfl ((heightBound_5 h hr.fin a).trans hr.ht)

theorem inlBound (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.RangeStepCondition w ∧ StepStepConditionCondition w δ R' ∧ h.heightImpl w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.firstMoment| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := mulIdentity_24 h hr.fin hδ
  have hm := matrixIdentity_7 h
  have hW : y.LowStepFtopData R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := L2Filtration.inlBoundNatAbs hδ hW hθ
  set r := y.discretize δ θ hδ
  refine ⟨r.shift (-θ), natAbsInProof_8 h _ (inlBound_3 h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact StepCondition.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [heightIdentity_10]; exact hle.trans hr.ht
  · have d1 := AemeasurableMeasurableFstTheory.distLeMul_22 r (-θ) 0
    have d2 := L2Filtration.distLeMul hδ y (θ := θ)
    rw [L2Filtration.natAbsEqX, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.shift (-θ)) r y
    rw [dist_comm r y] at this
    have hIcoMembership : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := AemeasurableMeasurableFstTheory.distLeMul_22 r (-θ) 0
    have d2 := L2Filtration.distLeMul hδ y (θ := θ)
    rw [L2Filtration.natAbsEqX, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.shift (-θ)) r y
    rw [dist_comm r y] at this
    have hIcoMembership : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := L2Filtration.subLeDist_2 hm (r.shift (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory
