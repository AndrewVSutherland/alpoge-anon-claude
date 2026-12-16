module

public import P.BinaryFormInterpolation.BinaryFormHeights.RangeCoeffEqPow

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.DivEqOfLtLeInverseOneTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.CoeffXPowSelfCoeffXMulZeroTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem matrixInvDefEq_2 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem matrixInvDefEq (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def evalNeZero_5 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.existsIsUnitFactorial v 0 1), algebraMap (𝓞 L) L (E.existsIsUnitFactorial v 0 0))

theorem toFInProof_10 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (evalIdentity k 1)) :
    (toF (𝔽 := L) (trdegEqCardinal E 1) * toF (𝔽 := L) (bbImpl E 1)) (v, i) m =
      rangeCoeff (coeffMembershipIdentity E ^ ((evalIdentity k 1 - 1 - m) / k) * X ^ (m : ℕ)) (evalIdentity k 1 - 1) (evalNeZero_5 E v) := by
  have hk : evalIdentity k 1 - 1 + 1 = evalIdentity k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, rangeCoeff, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, trdegEqCardinal, bbImpl, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, BinaryForms.rowPolynomial, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [matrixInvDefEq_2 _ (E.one v), matrixInvDefEq _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [evalNeZero_5, map_mul, map_pow, map_neg, hcoe]
  ring

theorem toFInProof_2 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (evalIdentity k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (trdegEqCardinal E 1) * toF (𝔽 := L) (bbImpl E 1)) (v, i) m = 0 := by
  rw [toFInProof_10 E v i hi m]
  have hj : (evalIdentity k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [evalIdentity]; omega) (by simp only [evalIdentity]; omega)
  have e : evalIdentity k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (evalIdentity k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, evalIdentity]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ evalIdentity k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [evalIdentity]; omega)
  rw [hj, pow_one, e, show coeffMembershipIdentity E = ∏ w, (C (E.existsIsUnitFactorial w 0 0) * X + C (E.existsIsUnitFactorial w 0 1)) from rfl,
    rangeCoeffIdentity_6 _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [evalNeZero_5, hcoe]
  ring

theorem toFInProof_3 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (evalIdentity k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (trdegEqCardinal E 1) * toF (𝔽 := L) (bbImpl E 1)) (v, i) m =
      (evalNeZero_5 E v).1 ^ (m : ℕ) * (evalNeZero_5 E v).2 ^ (evalIdentity k 1 - 1 - m) := by
  rw [toFInProof_10 E v i hi m]
  have hmlt := m.isLt
  have hj : (evalIdentity k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [evalIdentity] at *; omega)
  rw [hj, pow_zero, one_mul, rangeCoeffEqPow _ _ (by omega)]

theorem valueEqZero_528 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (x : Fin (evalIdentity k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (evalIdentity k 1), (if (m : ℕ) < k then (0 : L) else
      (evalNeZero_5 E v).1 ^ (m : ℕ) * (evalNeZero_5 E v).2 ^ (evalIdentity k 1 - 1 - m)) • x m = 0)
    (m : Fin (evalIdentity k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have hmlt : (m : ℕ) < 2 * k := by have := m.isLt; simpa [evalIdentity] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.existsIsUnitFactorial v 0 1) ≠ 0 := by
    intro v hvImpl
    apply h₀.2 v
    simp only [BinaryForms.Data.natDegreeNeEval, E.cast v, toF, Matrix.map_apply, hvImpl, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (evalNeZero_5 E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (evalNeZero_5 E v).2 / (evalNeZero_5 E v).1 := by
    intro v w hvw
    by_contra hNeInProof
    apply E.pairwise_point_ne hNeInProof
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [evalNeZero_5] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := evalIdentity k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (evalIdentity k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have hvImpl := congrArg φ (hx v)
      rw [map_sum, map_zero] at hvImpl
      simp only [map_smul, smul_eq_mul] at hvImpl
      have isIntegralAdjoin_72 : (evalNeZero_5 E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left isIntegralAdjoin_72
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) hvImpl
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, evalIdentity] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, evalIdentity] at *; omega)
  have hcoefImpl : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ hNeInProof
      rw [if_neg]
      intro heq
      apply hNeInProof
      ext
      have := m'.isLt
      simp only [hN, evalIdentity] at *
      omega
    · simp
  rw [← hcoefImpl, hQ, coeff_zero]

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.DivEqOfLtLeInverseOneTheory
