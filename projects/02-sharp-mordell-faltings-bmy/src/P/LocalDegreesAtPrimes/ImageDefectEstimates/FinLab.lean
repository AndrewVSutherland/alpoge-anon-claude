import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesSupportMonomialCondition
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesSupportMonomialCondition_7

variable (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem subEqZero_5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpOverPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0) :
    A.B.grpOverPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at top
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subIdentity_2, top]
  exact mul_eq_zero_of_right _ hn

theorem iocIdentity_3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) {n : A.X ℓ} (hn : (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0) :
    (A.natDegreeNeEval_2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpOverPrimes ℓ (y.step i) n := by
  rw [(A.natDegreeNeEval_2 ℓ).grpOverIdentity_2 y ((supportMonomialIff.2 hy).finiteDimensionalFieldRange one_pos) n hn]
  simp only [← A.B.hGrpOverIdentity_2]
  exact hy.stepEqIoc (fun S => A.B.grpOverPrimes ℓ S n) (subEqZero_5 A ℓ n) (subEqZero_4 A ℓ hn)

theorem matrixIdentity_728 (u : ℤ) (e : ℕ) : intMatrixCast A.F (PadicValIntPureTheory.ev u e) = monomialRow ((u : A.F), 1) e := by
  ext r i
  simp [monomialRow]

theorem iocEqRange_3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionCoeffCountAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionCoeffCountAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem rangeEqSum_2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matrixZMod (e + 1) = E.sumR + ∑ v, (E.z v).firstMoment := by
  have largeImpl := E.addEqSum_2 0
  have zero : FiniteMassSubmoduleSystem.rank (E.sections 0) = 0 := by rw [SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥, FiniteMassSubmoduleSystem.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeImpl
  refine (Finset.sum_range_sub (fun e => FiniteMassSubmoduleSystem.rank (E.sections e)) _).trans ?_
  rw [zero, largeImpl, A.eNNRealLeMetric, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]

theorem valueEqZero_243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matrixLimUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e' => (E.botIdentity_3 e').trans (SaturatedFamily.constEqBot_2 e').symm)
  rw [e, SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity _ (by simp), SaturatedFamily.constIdentity_3, subEqBot_6, bot_inf_eq, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot,
    mul_zero, sub_zero]

theorem topConstEq {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) {e : ℕ} (he : 2 * E.sumR < e) :
    (E.saturatedHull e).matrixLimUnder 1 z R = z.firstMoment := by
  have top : E.saturatedHull e = SaturatedFamily.const ⊤ := SaturatedFamily.ext (funext fun e' => (E.topIdentity_5 he e').trans (SaturatedFamily.constEqTop e').symm)
  rw [top, SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity _ (by simp), SaturatedFamily.constIdentity_3, subEqTop, top_inf_eq, mulEqPrime, sumIdentity_7,
    Fin.sum_univ_eq_sum_range fun i => FiniteMassSubmoduleSystem.rank (z.step (R - i)), ← hz.addEqRange, FiniteMassSubmoduleSystem.mass, add_sub_cancel_right]

theorem massEqRange {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : (E.h A.eNNRealLeMetric).matrixLimUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matrixLimUnder 1 z R - E.sumR * z.firstMoment := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionCoeffCountAt a)).matrixLimUnder 1 z R - if a < 0 then z.firstMoment else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionCoeffCountAt a)).matrixLimUnder 1 z R - if a ≤ 0 then z.firstMoment else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.firstMoment else 0) = E.sumR * z.firstMoment := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integralEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange_3 A E fun e => (E.saturatedHull e).matrixLimUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionCoeffCountAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq A E hz (by rw [Data.sectionCoeffCountAt]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionCoeffCountAt a = 0 by rw [Data.sectionCoeffCountAt]; omega, valueEqZero_243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end PrimesSupportMonomialCondition_7

open PrimesSupportMonomialCondition_7 in
theorem finLab (h : PrimesSupportMonomialCondition) : PrimesSupportMonomialCondition_7 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.onePointInfty hoff.1
  rw [E.stepIdentityUnusedVariablesEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [iocIdentity_3 A ℓ lab ((A.natDegreeNeEval_2 ℓ).integralIdentityIdentity _ 0).2.1]
  simp only [E.stepEqComapDistinct hoff, ← matrixIdentity_728]
  rw [iocEqRange_3 A E fun e => A.B.grpOverPrimes ℓ ((E.sections e).map (intMatrixCast A.F (PadicValIntPureTheory.ev u e))) _, massEqRange A E hz, rangeToReal]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    rangeEqSum_2 A E]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
