module

public import P.GaussianGeometryEstimates.Ultralimits.Continuous

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

structure MetricSpaceMatrixSlData {X Y : Type*} [MetricSpaceZeroMulActionCombClass X] [MetricSpace Y] [RadialMetricAction Y] (ι : X → Y) : Prop where
  matrixInProof : ∀ x z, RadialMetricAction.conePairing (ι x) (ι z) = matrixInProof x z

namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricSpaceZeroMulActionCombClass X] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {ι : X → Y}
  (h : MetricSpaceMatrixSlData ι)
include h

omit [IsCompleteCAT0 Y] in
theorem powEqFinrank (x : X) : RadialMetricAction.radius (ι x) ^ 2 = MetricSpaceZeroMulActionCombClass.matrixInProof x x := by
  rw [← RadialMetricAction.matrixEqPow, h.matrixInProof]
omit [IsCompleteCAT0 Y] in
theorem idealEqLog (x : X) : RadialMetricAction.radius (ι x) = idealEqLog x := by
  rw [← sq_eq_sq₀ (RadialMetricAction.valueNonneg _) dist_nonneg, h.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank]
omit [IsCompleteCAT0 Y] in
theorem distIdentity_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, RadialMetricAction.integrableOnEqIoi, MetricSpaceZeroMulActionCombClass.distEqSubmodule, h.powEqFinrank,
    h.powEqFinrank, h.matrixInProof]
omit [IsCompleteCAT0 Y] in
theorem aevalIff : ι 0 = 0 := by
  rw [← RadialMetricAction.iffDistEqZeroDistIdentity, h.idealEqLog]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, RadialMetricAction.integrableOnEqIoi, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_2]
  simp only [mul_pow, h.powEqFinrank, h.matrixInProof, MetricSpaceZeroMulActionCombClass.matrixIdentity_9, MetricSpaceZeroMulActionCombClass.matrixIdentity_90]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have n2Impl : RadialMetricAction.radius (ι x ⊞₂ ι z) ^ 2 = MetricSpaceZeroMulActionCombClass.matrixInProof (x ⊞ z) (x ⊞ z) := by
    rw [RadialMetricAction.powEqMatrix, h.powEqFinrank, h.powEqFinrank, h.matrixInProof, MetricSpaceZeroMulActionCombClass.hMatrixIdentity]
  refine RadialMetricAction.wIdentity ?_ ?_
  · exact (sq_le_sq₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _)).1 (by rw [n2Impl, h.powEqFinrank])
  · rw [n2Impl, h.matrixInProof, h.matrixInProof]
    linarith [MetricSpaceZeroMulActionCombClass.hMatrixBound_8 x x z, MetricSpaceZeroMulActionCombClass.hMatrixBound_8 z x z, MetricSpaceZeroMulActionCombClass.hMatrixIdentity x z,
      MetricSpaceZeroMulActionCombClass.matrixIdentity (x ⊞ z) x, MetricSpaceZeroMulActionCombClass.matrixIdentity (x ⊞ z) z, MetricSpaceZeroMulActionCombClass.matrixIdentity z x]
end MetricSpaceMatrixSlData

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)

theorem distIdentity_111 {x z : S.filterInProof_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.InlCondition y x) (h' : S.InlCondition y' z)
    (sl : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y) (sl' : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.tendstoGtDist h')
  simpa using P.tendstoGtDist_4 _ y y' 1 (T2SpaceCeilNatCastTheory.lamInProof_33 sl (le_max_left c c'))
    (T2SpaceCeilNatCastTheory.lamInProof_33 sl' (le_max_right c c'))
theorem mvPolynomialEqAeval_6 : ∃ ι : S.X → L2Filtration P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).shiftByNegFirstMoment = ι x) ∧
    ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.isBoundedAtImInftyGtModularForm a
  have ex : ∀ d : D, ∃ c y, S.InlCondition y d.1.1 ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := lamIdentity_18 d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq hslImpl using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    distIdentity_111 P (hq d) (hq d') (hslImpl d) (hslImpl d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.denseInProof_11.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → L2Filtration P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, xMembership_15 hy sl⟩).trans
      (dist_eq_zero.1 ((distIdentity_111 P (hq _) hy (hslImpl _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine continuousExtOnEq_2 (f := fun w : S.X × S.X => RadialMetricAction.conePairing (ι w.1) (ι w.2)) ?_
      MetricSpaceZeroMulActionCombClass.continuousGtMatrix ?_ x z
    · exact RadialMetricAction.continuousGtMatrix.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.tendstoGtMatrix_4 c y y' sl sl') (hy.tendstoGtLim hy')
  · have hm : (ι x).firstMoment = 0 := by
      refine continuousExtOnEq (f := fun w => (ι w).firstMoment) ?_ continuous_const ?_ x
      · exact (RadialMetricAction.continuousGtMatrix.comp (continuous_const.prodMk hc)).congr fun w =>
          (L2Filtration.matrixEqMul 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.tendstoGtLam_10 c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [L2Filtration.shiftByNegFirstMoment, hm, neg_zero, L2Filtration.natAbsEqX]
end IndepCondition

end ArithmeticProofFramework.Ultralimits
