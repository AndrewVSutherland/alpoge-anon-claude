module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount
public import P.DiophantineApplications.BoundedHeightCurvePoints.NatDegreeEqZeroOrPos

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open Polynomial

namespace CharZeroMonicCondition

variable {k : Type} [Field k] [CharZero k]

theorem supportEqCoeff {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def rangeNatDegree_22 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem coeffIdentity_222 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (rangeNatDegree_22 φ p).coeff j = φ (p.coeff j) :=
  supportEqCoeff _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def rangeNatDegree_17 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (rangeNatDegree_22 φ (H.coeff i))

theorem coeffIdentity_121 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((rangeNatDegree_17 φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [rangeNatDegree_17, supportEqCoeff, coeffIdentity_222]
  intro i hi
  ext j
  rw [coeffIdentity_222, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem evalEvalEqRange {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem natDegreeBound_18 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (rangeNatDegree_17 φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [coeffIdentity_121, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem coeffBound_9 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((rangeNatDegree_17 φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeffIdentity_121, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem evalEvalIdentity_2 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (rangeNatDegree_17 φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [evalEvalEqRange H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    evalEvalEqRange (rangeNatDegree_17 φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (natDegreeBound_18 φ H))
      (fun i => Nat.lt_succ_of_le ((coeffBound_9 φ H i).trans (hn i)))]
  simp only [map_sum, coeffIdentity_121]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem arithmeticCoeffCondition {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData.CoeffCondition_12 Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end CharZeroMonicCondition

open CharZeroMonicCondition in
theorem coeffPush : CharZeroMonicCondition := by
  intro k _ _ n P H _ hP hSumMemRange hH algebraMapInProof_158 hHn
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := rangeNatDegree_17 φ H with hGdef
  have hG0Impl : G ≠ 0 := fun h => hφ (by rw [← coeffIdentity_121, ← hGdef, h]; simp)
  have hRenameIdentity : G.natDegree ≤ H.natDegree := natDegreeBound_18 φ H
  have hCoeffMemSubring : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (coeffBound_9 φ H i).trans (hHn i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hG0Impl
    omega
  have key := Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData.natDegreeEqZeroOrPos (2 * n) P G hP hdvd (arithmeticCoeffCondition hSumMemRange.1 hSumMemRange.2)
    (arithmeticCoeffCondition (by have := hSumMemRange.1; omega) hCoeffMemSubring)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨hz1Impl, hz2⟩, rfl⟩
    refine ⟨hz1Impl, ?_⟩
    simp only [f, hGdef, evalEvalIdentity_2 φ H hHn, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end Corollaries.IntegralPointsOnCurves
