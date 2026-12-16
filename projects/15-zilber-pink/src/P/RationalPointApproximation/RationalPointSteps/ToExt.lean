module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.FixedSubsystems.Measure
public import P.GaloisGeometryBaseChange.FixedSubsystems.DisjointIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
public import P.GaloisGeometryBaseChange.ResidueStepBounds.HeightBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace ClearValueHdistTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixIdentity_7 (h : Ext L) : totalRank (h.W.M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass

theorem valueNonneg_63 (h : Ext L) (p : valuationSubringInProof L) : 0 ≤ h.logCard p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def toExtInProof_7 (h : SubmoduleMaskElimMaskData L) : h.CharZeroInjectiveCondition := ⟨∅, fun _ => L2Point.o, fun p => (h.surjectiveIffValuation p).integralIdentityEqZero⟩

theorem suppLogEqHeight_3 (h : SubmoduleMaskElimMaskData L) (y : h.W.M.F) : h.suppLog (toExtInProof_7 h) y = h.heightImpl y := by
  simp [SubmoduleMaskElimMaskData.suppLog, toExtInProof_7]

theorem distDistComm (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) (y y' : h.W.M.F) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X)
    (hn : (h.surjectiveIffValuation p).integralIdentity n = 0) :
    |(h.surjectiveIffValuation p).b y n - (h.surjectiveIffValuation p).b y' n| ≤ dist y y' * dist n L2Point.o := by
  have key := ((h.surjectiveIffValuation p).integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn (h.surjectiveIffValuation p).integralIdentityEqZero
  simp only [(h.surjectiveIffValuation p).valueEqZero_16, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 (matrixIdentity_7 h.toExt) y y') dist_nonneg)

theorem suppLogBound (h : SubmoduleMaskElimMaskData L) (ν : h.CharZeroInjectiveCondition) (y y' : h.W.M.F) (K : ℝ) (hK : h.heightImpl y' ≤ h.heightImpl y + K) :
    h.suppLog ν y' ≤ h.suppLog ν y + K + dist y' y * h.suppLog_2 ν := by
  unfold SubmoduleMaskElimMaskData.suppLog SubmoduleMaskElimMaskData.suppLog_2
  have key : ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.logCard p * dist (ν.n p) L2Point.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := distDistComm h p y y' (ν.n p) (ν.integralIdentity p)
    rw [dist_comm y y'] at hb
    have hw := valueNonneg_63 h.toExt p
    calc h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p) - h.logCard p * (h.surjectiveIffValuation p).b y' (ν.n p)
        = h.logCard p * ((h.surjectiveIffValuation p).b y (ν.n p) - (h.surjectiveIffValuation p).b y' (ν.n p)) := by ring
      _ ≤ h.logCard p * (dist y' y * dist (ν.n p) L2Point.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.logCard p * dist (ν.n p) L2Point.o) := by ring
  linarith

theorem monoLeft {h : Ext L} {K K' : Finset MixedAlphabetIndex} {x : h.W.M.F} (hK : K ⊆ K') (hx : RenamingDisjointCondition K x) :
    RenamingDisjointCondition K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem toExtInProof_10 {h : Ext L} {K : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : RenamingDisjointCondition K x) : RenamingDisjointCondition K x.shiftByNegFirstMoment := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  simp only [L2Filtration.shiftByNegFirstMoment, GaussianGeometry.natAbsIdentity_3, GaussianGeometry.subgroupEquivMatrixEq, e]

theorem monoLeftSubsetUnionLeft {h : Ext L} {K K' : Finset MixedAlphabetIndex} {x x' : h.W.M.F} (hx : RenamingDisjointCondition K x) (hx' : RenamingDisjointCondition K' x') :
    RenamingDisjointCondition (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := monoLeft Finset.subset_union_left hx g I' hg hd
  have e' := monoLeft Finset.subset_union_right hx' g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e e' ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq_2, e, e']

theorem polynomialIffBound_4 (h : Ext L) (y : h.W.M.F) : radius (polynomialIff y) ≤ radius y := by
  obtain ⟨hN, hyeq, -⟩ := h.matrixConditionEqMatrix y
  have hip := (h.matrixConditionIffPolynomialIff (h.matrixInProof_12 y)).1 hN _ (h.polynomialIffIdentity_3 y y 0 1).1
  have hsq := powEqMatrix (h.matrixInProof_12 y) (polynomialIff y)
  rw [← hyeq, hip] at hsq
  nlinarith [valueNonneg (polynomialIff y), valueNonneg y, sq_nonneg (radius (h.matrixInProof_12 y))]

theorem polynomialIffBound_2 (h : Ext L) (u u' : h.W.M.F) : radius (polynomialIff u) ≤ radius (polynomialIff u') + dist u u' :=
  ShareDistSmulTheory.distBound_16 u u'

end ClearValueHdistTheory

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem algebraMapGe_9 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.IsRatDisjointCondition algebraMapInProof := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.disjointIdentity_2
  obtain ⟨cBImpl, hCBound_2⟩ := h.measureInProof_4
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set hMap_22 : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with cardInProof_151
  have hPowEqOneLePow_8 : 8 ≤ hMap_22 := by nlinarith
  set b0Impl := max cBImpl 0 with maxInProof_121
  have hb0Impl : 0 ≤ b0Impl := le_max_right _ _
  have hB0 : h.LogPrimesLogCondition b0Impl := hCBound_2 b0Impl (le_max_left _ _)
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (hMap_22 + 1)) / Real.log 2 with hMdefImpl
  have hLogEqLogNonneg_17 : 0 ≤ Real.log (8 * (hMap_22 + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := b0Impl * (hMap_22 + 1) * M + |c0| / Real.log 2 with hLogIdentity_4
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * hMap_22 + 3 + K, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value hMap_22 b0Impl M K
  have hm := ClearValueHdistTheory.matrixIdentity_7 h.toExt
  have hR0Impl : 0 ≤ R := by linarith
  set valueNeZero_6 := radius (polynomialIff y) with polynomialIff_14
  have hValueNonnegIdentity_9 : 0 ≤ valueNeZero_6 := valueNonneg _
  have hValuePos_26 : valueNeZero_6 ≤ R :=
    (ClearValueHdistTheory.polynomialIffBound_4 h.toExt y).trans (ExpectSumCommExpectConstTheory.rBound_6 hm hR0Impl hy.range)
  obtain ⟨φ, J, mvPolynomialInProof_1026, measurableInProof_43, hPhaseIdentity, hJ0Impl, hRangeMembership, hN, hMvPolynomialEqAlgebraMap_2⟩ := hc0 y I₀ hy.mean
  rw [← polynomialIff_14] at hRangeMembership hMvPolynomialEqAlgebraMap_2
  set ε := δ / 8 with univErase_21
  have hε : 0 < ε := by positivity
  set R1Impl := hMap_22 * R + 2 * ε with toExtInProof_26
  obtain ⟨yr, hToExt_24, hToExt_18, hToExt_20, hToExt_23, hToExt_22⟩ :=
    SqrtOneTopUniqueTheory.heightBound_3 h.toExt (R' := R1Impl) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨rangeIff, hRangeIff_4, hRangeIff_5, hRangeIff, hRangeIff_3, hRangeIff_2⟩ :=
    SqrtOneTopUniqueTheory.heightBound_3 h.toExt (R' := R1Impl) hε mvPolynomialInProof_1026 hRangeMembership (by nlinarith) hPhaseIdentity
  have hToExt_2 : ε ≤ R1Impl := by nlinarith
  clear_value valueNeZero_6 ε R1Impl
  have prodMulDistribHprod := hB0 yr rangeIff ε R1Impl hε hToExt_2 hToExt_24 hRangeIff_4 hToExt_18 hRangeIff_5 (ClearValueHdistTheory.toExtInProof_7 h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, ClearValueHdistTheory.suppLogEqHeight_3] at prodMulDistribHprod
  set z := yr ⊞₂ rangeIff with ratFunc_83
  have iooCarrier_4 : h.RangeStepCondition z := h.piFiniteIccLe hToExt_24 hRangeIff_4
  have hLogLeR_2 : StepCondition z (2 * R1Impl) := StepCondition.eqTopIffLeIInf ⟨hToExt_18.2.1, hToExt_18.2.2⟩ ⟨hRangeIff_5.2.1, hRangeIff_5.2.2⟩
  have subringIdentity_57 : |yr.firstMoment| ≤ 2 * ε := by
    have e := L2Filtration.subLeDist_2 hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have hLinearIndependentSmulIdentity : |rangeIff.firstMoment| ≤ 2 * ε := by
    have e := L2Filtration.subLeDist_2 hm rangeIff φ
    rw [measurableInProof_43, sub_zero] at e
    linarith
  have hzmImpl : |z.firstMoment| ≤ 4 * ε := by
    rw [ratFunc_83, L2Filtration.addIdentity]
    have := abs_add_le yr.firstMoment rangeIff.firstMoment
    linarith
  have hr := Ext.IsRat.isMaximalIffAlgebraMap (h := h.toExt) iooCarrier_4 hLogLeR_2
  set x := y ⊞₂ φ with hxdef
  have hxm : x.firstMoment = 0 := by rw [hxdef, L2Filtration.addIdentity, hy.mean, measurableInProof_43, add_zero]
  have hDistStrictBound : dist z x ≤ 4 * ε := by
    have := distBound yr rangeIff y φ
    linarith
  have hValuationSubringEqLeOfLt : dist z.shiftByNegFirstMoment x ≤ 4 * ε := ((ResidueGeometry.distBound_2 hm z hxm).1).trans hDistStrictBound
  have hSSupIdentity : radius φ ≤ hMap_22 * valueNeZero_6 := ExpectSumCommExpectConstTheory.rBound_6 hm (by positivity) hRangeMembership
  have hDistEqDistComm : dist x y = radius φ := by rw [dist_comm]; exact distIdentity_4 y φ
  have hdist : dist z.shiftByNegFirstMoment y ≤ hMap_22 * valueNeZero_6 + 4 * ε := by
    have := dist_triangle z.shiftByNegFirstMoment x y
    linarith
  have hPolynomialIffIdentity_4 : polynomialIff x = 0 := (ResidueGeometry.matrixConditionIffPolynomialIff x).1 hN
  have hPrNePolynomial : radius (polynomialIff z.shiftByNegFirstMoment) ≤ 4 * ε := by
    have := ClearValueHdistTheory.polynomialIffBound_2 h.toExt z.shiftByNegFirstMoment x
    rw [hPolynomialIffIdentity_4, valueEqZero_8] at this
    linarith
  set Λ := Real.log (2 * R / δ) with expInProof_162
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hValueNonneg_23 : 0 ≤ Λ := hLogIdentity_3.le.trans hΛ
  clear_value Λ
  have hPowEqBy_77 : 2 * ε ≤ R := by rw [univErase_21]; linarith
  have hAddIdentity_190 : R1Impl ≤ (hMap_22 + 1) * R := by rw [toExtInProof_26]; linarith
  have hTransLeIdentity_6 : 0 < R1Impl := hε.trans_le hToExt_2
  have hL1Impl : Real.log (2 * R1Impl / ε) ≤ Real.log (8 * (hMap_22 + 1)) + Λ := by
    rw [expInProof_162, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * R1Impl / ε = 16 * R1Impl / δ := by rw [univErase_21]; field_simp; ring
      _ ≤ 16 * ((hMap_22 + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (hMap_22 + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (hMap_22 + 1)) ≤ Real.log (8 * (hMap_22 + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLogIdentity_3]
    exact mul_le_mul_of_nonneg_left hΛ hLogEqLogNonneg_17
  have hL : Real.log (2 * R1Impl / ε) ≤ M * Λ := by
    calc Real.log (2 * R1Impl / ε) ≤ Real.log (8 * (hMap_22 + 1)) + Λ := hL1Impl
      _ ≤ Real.log (8 * (hMap_22 + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [hMdefImpl]; ring
  have hL0Impl : 0 ≤ Real.log (2 * R1Impl / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hAddIdentity_169 : 0 ≤ hMap_22 + 1 := by linarith only [hPowEqOneLePow_8]
  have hLogEqBy_109 : b0Impl * R1Impl * Real.log (2 * R1Impl / ε) ≤ b0Impl * (hMap_22 + 1) * M * (R * Λ) := by
    calc b0Impl * R1Impl * Real.log (2 * R1Impl / ε) ≤ b0Impl * ((hMap_22 + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAddIdentity_190 hb0Impl) hL hL0Impl (mul_nonneg hb0Impl (mul_nonneg hAddIdentity_169 hR0Impl))
      _ = b0Impl * (hMap_22 + 1) * M * (R * Λ) := by ring
  have hHeightEqBy_3 : h.heightImpl rangeIff ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * valueNeZero_6 ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hValueNonnegIdentity_9).trans (mul_le_mul_of_nonneg_left hValuePos_26 (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLogIdentity_3]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) hR0Impl)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, hRangeIff_3, hMvPolynomialEqAlgebraMap_2]
  have hMulEqMulNonneg_45 : 0 ≤ R * Λ := mul_nonneg hR0Impl hValueNonneg_23
  have hAlgebraMapIdentity_122 : K ≤ algebraMapInProof := by linarith only [hAlgebraMapLeT, hPowEqOneLePow_8, hK]
  have hHeightEqBy : h.heightImpl z ≤ h.heightImpl y + algebraMapInProof * R * Λ := by
    have e2 : K * (R * Λ) ≤ algebraMapInProof * (R * Λ) := mul_le_mul_of_nonneg_right hAlgebraMapIdentity_122 hMulEqMulNonneg_45
    have e3Impl : K * (R * Λ) = b0Impl * (hMap_22 + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [hLogIdentity_4]; ring
    have : algebraMapInProof * R * Λ = algebraMapInProof * (R * Λ) := by ring
    rw [this]
    linarith only [e2, e3Impl, prodMulDistribHprod, hToExt_23, hHeightEqBy_3, hLogEqBy_109]
  have hFinrankIdentity : h.heightImpl z.shiftByNegFirstMoment ≤ h.heightImpl y + algebraMapInProof * R * Λ := hr.ht.trans hHeightEqBy
  have hcR : (2 * hMap_22 + 3) * R ≤ algebraMapInProof * R := mul_le_mul_of_nonneg_right (by linarith only [hAlgebraMapLeT, hK]) hR0Impl
  have continuousInProof_100 : hMap_22 * valueNeZero_6 ≤ algebraMapInProof * valueNeZero_6 := mul_le_mul_of_nonneg_right (by linarith only [hAlgebraMapLeT, hK, hPowEqOneLePow_8]) hValueNonnegIdentity_9
  have hLtInProof_15 : 8 * ε = δ := by rw [univErase_21]; ring
  refine ⟨z.shiftByNegFirstMoment, J, hJ0Impl, ClearValueHdistTheory.toExtInProof_10 (ClearValueHdistTheory.monoLeftSubsetUnionLeft hToExt_20 hRangeIff), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * R1Impl = 2 * (hMap_22 * R) + 4 * ε := by rw [toExtInProof_26]; ring
      linarith only [e, hzmImpl, hcR, hLtInProof_15, hδ1, hR]
    · linarith only [hy.ht, hHeightEqBy]
  · linarith only [hdist, continuousInProof_100, hLtInProof_15, hε]
  · linarith only [hPrNePolynomial, hLtInProof_15, hε]
  · intro ν
    exact ClearValueHdistTheory.suppLogBound h ν y z.shiftByNegFirstMoment _ hFinrankIdentity

end SubmoduleMaskElimMaskData


end ZeroFreeHalfPlane.Field
