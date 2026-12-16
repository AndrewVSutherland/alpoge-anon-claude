import P.LocalDegreesAtPrimes.ImageDefectSums.SubStepCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Shift
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace CardIocSumNonposTheory

theorem subEqZero_5 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) : A.B.grpOverPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    A.B.grpOverPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at top
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subIdentity_2, top]
  exact mul_eq_zero_of_right _ hn

theorem stepIdentity_5 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) : (A.natDegreeNeEval_2 q).b y n = ∫ c, A.B.grpOverPrimes q (y.step c) n := by
  simp only [(A.natDegreeNeEval_2 q).grpOverIdentity_2 y hy n hn, NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2]

theorem constIdentity_7 (A : SubmoduleMaskElimMaskData) (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k (L2Filtration.const c : A.M.F) = L2Filtration.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10, L2Filtration.constEqBot, L2Filtration.constEqBot, L2Filtration.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem subCenterLe (A : SubmoduleMaskElimMaskData) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k y).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have center : dist y (L2Filtration.const (L2Filtration.firstMoment y)) = radius y.shiftByNegFirstMoment := by
    have e := L2Filtration.distEqPow_3 hm y (L2Filtration.firstMoment y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (valueNonneg _) two_ne_zero).1 e
  calc radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k y).shiftByNegFirstMoment
      ≤ dist (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k y) (L2Filtration.const
          (max (min (L2Filtration.firstMoment y) a) (L2Filtration.firstMoment y + -(k : ℝ)))) :=
        L2Filtration.distBound_72 hm _ _
    _ = dist (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k y) (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k (L2Filtration.const (L2Filtration.firstMoment y) : A.M.F)) := by
        rw [constIdentity_7]
    _ ≤ dist y (L2Filtration.const (L2Filtration.firstMoment y)) := Ultralimits.AddMonoidAlgebraCondition.distBound_62 _ _
    _ = radius y.shiftByNegFirstMoment := center

end CardIocSumNonposTheory

open CardIocSumNonposTheory in
theorem subBound_19 (split : SummableNeTopOfTsumNeTopTheory.SubStepCondition) : PrimesIntegralIdentityCondition_3 := by
  intro A q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.RangeStepCondition (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBound_6 Ultralimits.AddMonoidAlgebraCondition.stepCondition_5
  have hStepIdentityIdentity := split A y R hlab a L (fun S => A.asIdealEqP S) A.degEqZero A.degEqZero_2
  have fEqSum := split A y R hlab a L (fun S => A.B.grpOverPrimes q S n) (subEqZero_5 A q n) (subEqZero_4 A q hn)
  have hIocIdentity : ∑ i ∈ Finset.Ioc a (a + L), A.asIdealEqP (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.submonoidEndNonpos (hfin.2 _)
  refine ⟨⟨existsRangeAtTop, Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10 a L hlab, ?_⟩, subCenterLe A _ _ y, ?_, ?_⟩
  · simp only [SubmoduleMaskElimMaskData.D]
    linarith
  · intro P
    ext1
    funext c
    rw [SubmoduleMaskElimMaskData.resEqRed, Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10, Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10]
    split_ifs <;> rfl
  · obtain ⟨l, hl, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.polynomialInProof_2 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have hSumLeCardNsmulIdentity := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.polynomialInProof_2 q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulIdentity
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.polynomialInProof_2 q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.asIdealEqP (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpOverPrimes q (y.step (i : ℝ)) n := by
      simp only [SubmoduleMaskElimMaskData.polynomialInProof_2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.grpOverPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.B.grpOverPrimes q ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpOverPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [SubmoduleMaskElimMaskData.logInProof_2, SubmoduleMaskElimMaskData.D]
    rw [stepIdentity_5 A q existsRangeAtTop.1 hn, stepIdentity_5 A q hfin.1 hn]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
