import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesIsCoprimeCondition

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIsCoprimeCondition_2
variable {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem finInProof_5 (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem imageSubset {q : A.F × A.F} (hq : E.subalgebraMvPolynomial q) : A.RangeStepCondition (E.ringHomBound q) := by
  rw [← E.stepIdentityUnusedVariablesEq hq]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinaryForms.Data.stepIdentity_4, E.isSaturatedIdentity _ hq.1]
  exact SubmoduleSystem.GeneratedBy.map _ (E.submoduleSystem_2 (fun v => (E.fin v).2) _ _).1

theorem onePointInfty {q : A.F × A.F} (hq : E.subalgebraMvPolynomial q) : BinaryForms.IsIntegerStepWithin (E.ringHomBound q) E.sumR :=
  E.stepIdentityUnusedVariablesEq hq ▸ E.onePointInfty hq.1

theorem subEqZero_5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpOverPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0) :
    A.B.grpOverPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at top
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subIdentity_2, top]
  exact mul_eq_zero_of_right _ hn

theorem iocIdentity_3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) {n : A.X ℓ}
    (hn : (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0) :
    (A.natDegreeNeEval_2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpOverPrimes ℓ (y.step i) n := by
  have hy' := supportMonomialIff.2 hy
  have integral : (A.natDegreeNeEval_2 ℓ).b y n = ∫ c, A.B.grpOverPrimes ℓ (y.step c) n := by
    simp only [(A.natDegreeNeEval_2 ℓ).grpOverIdentity_2 y (hy'.finiteDimensionalFieldRange one_pos) n hn, NumberFieldPrimesPlaceDegData.grpOverPrimes,
        A.B.hGrpOverIdentity_2]
  rw [integral, hy'.stepEqIoc one_pos (fun S => A.B.grpOverPrimes ℓ S n) (subEqZero_5 ℓ n) (subEqZero_4 ℓ hn)
      (mul_one _).ge]
  simp

theorem iocEqRange_2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem rangeEqAdd {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step (R - j)) = R + y.firstMoment := by
  rw [← hy.addEqRange, A.eNNRealLeMetric, mul_one, add_comm]

theorem rangeIdentity_26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow {q : A.F × A.F} (hq : E.subalgebraMvPolynomial q) :
    ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank ((E.ringHomBound q).step (E.sumR - j))) =
      radius (E.ringHomBound q) ^ 2 - E.sumR ^ 2 := by
  simp only [E.rangeIdentity_12 hq.1, E.stepIdentityUnusedVariablesEq hq]
  rw [(onePointInfty E hq).powEqFinrank, A.eNNRealLeMetric, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      rangeIdentity_26,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem logBound_9 (R : ℕ) : (2 * R : ℕ) * (5 * lamBinEntropy (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEntropy (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [lamBinEntropy, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end PrimesIsCoprimeCondition_2

open PrimesIsCoprimeCondition_2 in
theorem intFin (stepsInProof : PrimesIsCoprimeCondition_3) (comonInProof : IsCoprimeSupportMonomialCondition) (hclosedInProof : IocStepCondition) :
    PrimesIsCoprimeCondition_2 := by
  intro A k E p 𝔓 hc hp hd
  have int := onePointInfty E hp
  have fin := imageSubset E hp
  have hSteps := rangeEqPow E hp
  have gam := A.dg.nonpos _ (finInProof_5 E 0)
  set y := E.ringHomBound ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpOverPrimes ℓ (y.step ((E.sumR : ℝ) - j))
    ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.sumR), ((A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j)) +
      ht p * (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank (y.step ((E.sumR : ℝ) - j))) + FiniteMassSubmoduleSystem.rank
          (y.step ((E.sumR : ℝ) - j)) * L -
      5 * lamBinEntropy (4 * E.sumR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.sumR),
          (b j + A.asIdealEqP (y.step ((E.sumR : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [stepsInProof A E p 𝔓 j hc hp hd, comonInProof A E p j hc hp hj,
        monotoneInProof_4 (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  have expIdentityMemSubalgebra : ∑ j ∈ Finset.range (2 * E.sumR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natDegreeNeEval_2 ℓ).b y
      ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [iocIdentity_3 ℓ int ((A.natDegreeNeEval_2 ℓ).integralIdentityIdentity _ 0).2.1, ← Finset.mul_sum,
      iocEqRange_2 _ fun a => A.B.grpOverPrimes ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.sumR), A.asIdealEqP (y.step ((E.sumR : ℝ) - j)) = -A.D y := by
    rw [hclosedInProof A y E.sumR fin int, neg_neg, iocEqRange_2 _ fun a => A.asIdealEqP (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * lamBinEntropy _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.sections j), hSteps, rangeEqAdd int, expIdentityMemSubalgebra, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [logBound_9 E.sumR]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
