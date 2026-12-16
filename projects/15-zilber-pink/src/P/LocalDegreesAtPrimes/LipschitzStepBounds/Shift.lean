module

public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.MidLeMinIff
public import P.GaussianGeometryEstimates.Ultralimits.EvalIff
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
open RadialMetricAction L2Filtration

section Shift
variable {L : Type*} [CompleteRankLattice L] (a : ℝ) (k : ℝ≥0) (y : L2Filtration L)

def shift : ℤ := ⌊(mid a k y).firstMoment⌋

def midNatAbs : L2Filtration L := (mid a k y).shift (-shift a k y : ℤ)

def natAbsShift : L2Filtration L := (sumMemSubmodule_2 a k y).shift (shift a k y)

theorem yIdentity_20 : natAbsShift a k y ⊞₂ midNatAbs a k y = y := by
  rw [natAbsShift, midNatAbs, natAbsIdentity_2, boxMidIdentityEq (sumMemSubmodule_2 a k y), natAbsIdentity_2, natAbsIdentity,
    boxMidIdentityEq, midEqY]
  simp

theorem stepCondition_13 : StepCondition_4 (natAbsShift a k y) (midNatAbs a k y) :=
  (stepCondition_5.natAbsInProof _).stepCondition_7 (stepConditionMid.natAbsInProof _)

variable (hm : ArithmeticProofFramework.totalRank L = 1)
include hm

theorem oneBound_101 : |(midNatAbs a k y).firstMoment| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).firstMoment
  have h₁ := Int.lt_floor_add_one (mid a k y).firstMoment
  rw [midNatAbs, natAbsEqAdd, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem shiftLeAdd : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (TransIsBigOCeilLtAddOneTheory.subZeroLattice hm
    (midInProof (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).firstMoment
  have h₁ := Int.lt_floor_add_one (mid a k y).firstMoment
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem castNegAbsNeg : (midNatAbs a k y).LowStepFtopData (2 * k + 1) := by
  have := natAbsInProof_9 (midInProof (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using shiftLeAdd a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem distBound_120 {v : L2Filtration L} {r : ℝ} (h : v.LowStepFtopData r) :
    ∃ w : L2Filtration L, w.LowStepFtopData (r + (2 * k + 1)) ∧ dist (natAbsShift a k y) w ≤ dist y v := by
  refine ⟨(sumMemSubmodule_2 a k v).shift (shift a k y), ?_, ?_⟩
  · have := natAbsInProof_9 (lowStepIdentity (a := a) (k := k) h) (shiftLeAdd a k y hm)
    convert this using 1
    ring
  · rw [natAbsShift, distIdentity_17]
    exact distBound_62 y v

theorem distLeStep_4 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midNatAbs a k y).shiftByNegFirstMoment (t • ofLatticeElement (y.step j)).shiftByNegFirstMoment ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : RadialMetricAction.radius (ofLatticeElement (y.step j)).shiftByNegFirstMoment ≤ 1 := (rBound_2 hm _).trans <| by
    nlinarith [powIdentity_5 (y.step j), (RealValuedLattice.strictMonotoneLe_2 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ RadialMetricAction.radius (ofLatticeElement (y.step j)))]
  have isOpenMemTarget := Real.abs_le_sqrt (distLeStep_2 (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at isOpenMemTarget
  rw [midNatAbs, natAbsIdentity_6 hm]
  refine (dist_triangle _ ((k : ℝ≥0) • ofLatticeElement (y.step j)).shiftByNegFirstMoment _).trans
    (add_le_add ((distBound_2 hm _ _).trans isOpenMemTarget) ?_)
  rw [eqOrNeFieldSimpEq, eqOrNeFieldSimpEq, RadialMetricAction.dist_smul_smul_eq_abs_sub]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section OnePointZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem supportMonomialMid (h : BinaryForms.IsIntegerStepWithin y ρ) : BinaryForms.IsIntegerStepWithin (mid a k y) k := by
  refine BinaryForms.IsIntegerStepWithin.lowLeRfl (fun c => ?_) (by simpa using midInProof (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [midEqStep, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem supportMonomial_10 (h : BinaryForms.IsIntegerStepWithin y ρ) : BinaryForms.IsIntegerStepWithin (sumMemSubmodule_2 a k y) (ρ + k) := by
  refine BinaryForms.IsIntegerStepWithin.lowLeRfl (fun c => ?_) (by simpa using lowStepIdentity (a := a) (k := k) h.existsComputableEffectiveCase)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [stepIdentity_10, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem supportMonomial_26 (hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1) (h : BinaryForms.IsIntegerStepWithin y ρ) :
    BinaryForms.IsIntegerStepWithin (midNatAbs a k y) (2 * k + 1) :=
  .lowLeRfl ((supportMonomialMid a k h).natAbsInProof _).1 (by simpa using castNegAbsNeg (a : ℝ) (k : ℝ≥0) y hm)

theorem supportMonomial_24 (hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1) (h : BinaryForms.IsIntegerStepWithin y ρ) :
    BinaryForms.IsIntegerStepWithin (natAbsShift a k y) (ρ + (2 * k + 1)) := by
  refine .lowLeRfl ((supportMonomial_10 a k h).natAbsInProof _).1 ?_
  rw [natAbsShift]
  convert natAbsInProof_9 (lowStepIdentity (a := a) (k := k) h.existsComputableEffectiveCase)
    (shiftLeAdd (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end OnePointZModCondition

section HyperbolicUniformPointsCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem subBoundNatAbs (h : S.A.IsFiniteStepGenerated y) : S.A.IsFiniteStepGenerated (midNatAbs a k y) :=
  (h.subBound_6 stepConditionMid).natAbsInProof _

theorem subBoundNatAbs_2 (h : S.A.IsFiniteStepGenerated y) : S.A.IsFiniteStepGenerated (natAbsShift a k y) :=
  (h.subBound_6 stepCondition_5).natAbsInProof _

theorem addIdentity_240 (h : BinaryForms.IsIntegerStepWithin y ρ) :
    S.d.D (natAbsShift a k y) + S.d.D (midNatAbs a k y) = S.d.D y := by
  have hr := supportMonomial_10 a k h
  have hw := supportMonomialMid a k h
  obtain ⟨hb, hs⟩ := IndepCondition.iocIdentity_10 hr hw (stepCondition_5.stepCondition_7 stepConditionMid) S.d.deg
  rw [natAbsShift, midNatAbs, TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5, TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5]
  unfold ArakelovDegree.D
  conv_rhs => rw [← midEqY (a : ℝ) (k : ℝ≥0) y]
  rw [hr.stepEqIoc _ S.d.degEqZero S.d.degEqZero_2, hw.stepEqIoc _ S.d.degEqZero S.d.degEqZero_2,
    hb.stepEqIoc _ S.d.degEqZero S.d.degEqZero_2, hs]
  ring

theorem aLtDeg (fin : S.A.IsFiniteStepGenerated y) (h : BinaryForms.IsIntegerStepWithin y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midNatAbs a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, powMemO⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [midNatAbs, TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5, ArakelovDegree.D, (supportMonomialMid a k h).stepEqIoc _ S.d.degEqZero
    S.d.degEqZero_2, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, midEqStep, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum powMemO
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, midEqStep, show x ≤ 0 by omega, S.d.degEqZero_2]

end HyperbolicUniformPointsCondition

end ArithmeticProofFramework.Ultralimits.AddMonoidAlgebraCondition
