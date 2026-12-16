module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}


private theorem valueNeZero_4 {K : Type} [Field K] (s : OnePoint K) : BinaryForms.homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [BinaryForms.homogeneousCoords]
  | coe a => simp [BinaryForms.homogeneousCoords]

theorem supportMonomialNeZero_2 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (BinaryForms.homogeneousCoords s).1 * (BinaryForms.homogeneousCoords t).2 - (BinaryForms.homogeneousCoords s).2 * (BinaryForms.homogeneousCoords t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [BinaryForms.homogeneousCoords]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [BinaryForms.homogeneousCoords]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [BinaryForms.homogeneousCoords, sub_eq_zero] using hab

theorem pairwiseGtMul {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (P : Nat.Primes) (nd : Fin k → OnePoint (AlgebraicClosureZMod P))
    (hnd : Function.Injective nd) (mulLeAdd : ∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0 : ℤ) : AlgebraicClosureZMod P) = 0 :=
    (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have hdetImpl : ((E.existsIsUnitFactorial v).det : AlgebraicClosureZMod P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at hdetImpl
  push_cast at hdetImpl
  have hx := mulLeAdd v
  have hy := mulLeAdd w
  simp only [mvPolynomialInProof_32] at hx hy
  set a0 : AlgebraicClosureZMod P := (E.existsIsUnitFactorial v 0 0 : AlgebraicClosureZMod P)
  set a1 : AlgebraicClosureZMod P := (E.existsIsUnitFactorial v 0 1 : AlgebraicClosureZMod P)
  set b0Impl : AlgebraicClosureZMod P := (E.existsIsUnitFactorial w 0 0 : AlgebraicClosureZMod P)
  set b1Impl : AlgebraicClosureZMod P := (E.existsIsUnitFactorial w 0 1 : AlgebraicClosureZMod P)
  set x := BinaryForms.homogeneousCoords (nd v)
  set y := BinaryForms.homogeneousCoords (nd w)
  have hb : b0Impl ≠ 0 ∨ b1Impl ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hDistBound_9 : ((E.existsIsUnitFactorial w).det : AlgebraicClosureZMod P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at hDistBound_9
    push_cast at hDistBound_9
    have : (E.existsIsUnitFactorial w 0 0 : AlgebraicClosureZMod P) = 0 := hcon.1
    have : (E.existsIsUnitFactorial w 0 1 : AlgebraicClosureZMod P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : b0Impl * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : b1Impl * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := supportMonomialNeZero_2 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have ha1Impl : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, ha1Impl] at hdetImpl
  simp at hdetImpl

def logInProof_19 {k : ℕ} (d : ArakelovDegree A) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) : ℝ :=
  2 * E.sumR * (∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))

open Classical in
theorem primesOnePoint (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (AlgebraicClosureZMod P)), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.reduceFiltration P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        radius ((E.h A.mass).fiber p) ^ 2 ≤ radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.EvalGtNcardCondition (2 * logInProof_19 d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.reduceFiltration P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radius ((E.h A.mass).fiber p) ^ 2 + 1 := by
  obtain ⟨evalInProof_2, hEvalGoodReduction, hsum, hred⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (AlgebraicClosureZMod P)), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.reduceFiltration P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = radius ((E.h A.mass).fiber p) ^ 2 + 2 * evalInProof_2 P := by
    intro P nd hnd mulLeAdd z hz s p hp
    obtain ⟨E', hEImpl⟩ := E.existsResInt P (pairwiseGtMul E P nd hnd mulLeAdd)
    have h1 : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s = E'.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s) := by
      refine singleLeSumZeroLeEq (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := mulLeAdd v
        simp only [mvPolynomialInProof_32] at this
        simp only [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, intMatrixCast, Matrix.map_apply]
        exact this
      · intro v; rw [hEImpl.2.1 v, hz v]
    rw [h1]
    exact (hred P E' hEImpl).1 p (BinaryForms.homogeneousCoords s) hp (valueNeZero_4 s)
  refine ⟨fun P nd hnd mulLeAdd z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd mulLeAdd z hz s p hp]
    linarith [hEvalGoodReduction P]
  · unfold TotalDegreeRegularCondition.EvalGtNcardCondition
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.reduceFiltration P (E.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radius ((E.h A.mass).fiber p) ^ 2 + 1 with hF
    have hbig : ∀ P ∈ F, 1 < 2 * evalInProof_2 P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd mulLeAdd z hz s p hp
      rw [key P nd hnd mulLeAdd z hz s p hp]
      linarith
    have hΛ := ω.hValuePos_5
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * evalInProof_2 P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.addLeCard_3 P hS
            _ ≤ 2 * evalInProof_2 P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [hbig P hP]
      _ = 2 * (∑ P ∈ F, evalInProof_2 P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * logInProof_19 d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold logInProof_19
          linarith


end ZeroFreeHalfPlane
