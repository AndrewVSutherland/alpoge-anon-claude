module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp
public import P.LocalDegreesAtPrimes.PadicLogBounds.LogNonneg

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem logNonneg_75 (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using logNonneg_60 2 H m

theorem logBound_49 {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (hR : 1 ≤ E.sumR) {e : ℕ} (he : e ≤ 2 * E.sumR + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have h := RedDisjointEmptyLeftTheory.logLeDeg E d hR he s
  have h0 := d.nonpos _ (ArithmeticGaussianGeometry.finInProof E.toData E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem logNonnegENNReal {C : ℝ} (hC : 90 ≤ C) : d.LogDegCondition C := by
  intro k E e he hR
  have hm := logNonneg_75 E.H E.sumR
  refine ⟨?_, fun P => A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => RedDisjointEmptyLeftTheory.subBound_10 E d h e⟩
  · have h := RedDisjointEmptyLeftTheory.logLeDeg E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := logBound_49 d E hR he s
    nlinarith

theorem evalEvalNonneg {C : ℝ} (hC : 90 ≤ C) : d.EvalPrimesCondition C := by
  intro k E
  refine ⟨RedDisjointEmptyLeftTheory.evalInProof_2 E, RedDisjointEmptyLeftTheory.evalNonnegInProof E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedDisjointEmptyLeftTheory.powEqEval E h hp hp', fun p hp => RedDisjointEmptyLeftTheory.distIdentity_31 E h hp⟩⟩
  have hm := logNonneg_75 E.H E.sumR
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR
  · have : ∀ P ∈ s, RedDisjointEmptyLeftTheory.evalInProof_2 E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := RedDisjointEmptyLeftTheory.evalLeRange E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.sumR := hR
    calc ∑ P ∈ s, RedDisjointEmptyLeftTheory.evalInProof_2 E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.sumR),
            A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E (j + 1)) (RedDisjointEmptyLeftTheory.numMemSpan E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (RedDisjointEmptyLeftTheory.evalLeRange E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ s,
            A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E (j + 1)) (RedDisjointEmptyLeftTheory.numMemSpan E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (∑ v, d.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.sumR + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact logBound_49 d E hR1 hj' s
      _ = 2 * E.sumR * (∑ v, d.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.sumR * (∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end ZeroFreeHalfPlane.ModelCondition
