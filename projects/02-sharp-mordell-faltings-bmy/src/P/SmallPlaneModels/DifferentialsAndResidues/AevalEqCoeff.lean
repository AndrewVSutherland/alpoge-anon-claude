module
public import P.SmallPlaneModels.DifferentialsAndResidues.PowEqValuationIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private lemma algebraMapLeOne_4 (b : valuationSubringInProof k F) (c : k) : b.1 (algebraMap k F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [b.2.2 c hc]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private lemma withZeroIdentity_20 {b : valuationSubringInProof k F} {t : F} (hb : b.valuationIdentity t = -1) :
    b.1 t = WithZero.exp 1 := by
  have h0 : b.1 t ≠ 0 := by
    intro h
    simp [valuationSubringInProof.valuationIdentity, h] at hb
  unfold valuationSubringInProof.valuationIdentity at hb
  rw [← WithZero.exp_log h0]
  congr 1
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private lemma aevalLeMax {b : valuationSubringInProof k F} {t : F} (ht : b.1 t = WithZero.exp 1) (Q : k[X])
    {m : ℕ} (hQ : Q.natDegree ≤ m) : b.1 (aeval t Q) ≤ WithZero.exp (m : ℤ) := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hi' : i ≤ m := by
    have := Finset.mem_range.1 hi
    omega
  rw [Algebra.smul_def, map_mul, map_pow, ht, ← WithZero.exp_nsmul]
  calc b.1 (algebraMap k F (Q.coeff i)) * WithZero.exp (i • (1 : ℤ))
      ≤ 1 * WithZero.exp (i • (1 : ℤ)) :=
        mul_le_mul' (algebraMapLeOne_4 b _) le_rfl
    _ ≤ WithZero.exp (m : ℤ) := by
        rw [one_mul, WithZero.exp_le_exp]
        simpa using hi'

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private lemma aevalEqWithZero {b : valuationSubringInProof k F} {t : F} (ht : b.1 t = WithZero.exp 1) {B : k[X]}
    (hB : B.Monic) : b.1 (aeval t B) = WithZero.exp (B.natDegree : ℤ) := by
  have hpowImpl : b.1 (t ^ B.natDegree) = WithZero.exp (B.natDegree : ℤ) := by
    rw [map_pow, ht, ← WithZero.exp_nsmul]
    simp
  have hlt : b.1 (∑ i ∈ Finset.range B.natDegree, algebraMap k F (B.coeff i) * t ^ i) <
      b.1 (t ^ B.natDegree) := by
    rw [hpowImpl]
    refine Valuation.map_sum_lt _ (by simp) fun i hi => ?_
    rw [map_mul, map_pow, ht, ← WithZero.exp_nsmul]
    calc b.1 (algebraMap k F (B.coeff i)) * WithZero.exp (i • (1 : ℤ))
        ≤ 1 * WithZero.exp (i • (1 : ℤ)) :=
          mul_le_mul' (algebraMapLeOne_4 b _) le_rfl
      _ < WithZero.exp (B.natDegree : ℤ) := by
          rw [one_mul, WithZero.exp_lt_exp]
          simpa using Finset.mem_range.1 hi
  conv_lhs => rw [hB.as_sum]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [Valuation.map_add_eq_of_lt_left _ hlt, hpowImpl]

private lemma aevalEqZero_152 {t : F} (ht : CoeffSubfieldCondition k t) {b : valuationSubringInProof k F} (hb : b.valuationIdentity t < 0)
    (q : k[X]) : existsPresheafStalk k t b (aeval t q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, huHcardIdentity ht, hp, hq, add_zero]
  | monomial n a =>
    rw [aeval_monomial, algebraMapEqMul ht, ← zpow_natCast, powEqValuationIdentity ht _ _ hb]
    simp [show (n : ℤ) ≠ -1 by omega]

theorem aevalEqCoeff_12 {t : F} (ht : CoeffSubfieldCondition k t) {b : valuationSubringInProof k F} (hb : b.valuationIdentity t = -1)
    (N : k[X]) {B : k[X]} (hB : B.Monic) :
    existsPresheafStalk k t b (aeval t N / aeval t B) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  have hB0 : aeval t B ≠ 0 := fun h => ht.1 ⟨B, hB.ne_zero, h⟩
  have hvt := withZeroIdentity_20 hb
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hvt
    exact WithZero.exp_ne_zero hvt.symm
  have hsplit : aeval t N / aeval t B = aeval t (N %ₘ B) / aeval t B + aeval t (N /ₘ B) := by
    conv_lhs => rw [← modByMonic_add_div N B]
    rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hB0]
  rw [hsplit, huHcardIdentity ht, aevalEqZero_152 ht (by omega), add_zero]
  rcases Nat.eq_zero_or_pos B.natDegree with hn | hn
  · obtain rfl : B = 1 := (Polynomial.Monic.natDegree_eq_zero hB).1 hn
    have := algebraMapEqMul ht b 0 0
    simpa [modByMonic_one] using this
  · have hDegreeLeMul : ∀ j, B.natDegree ≤ j → (N %ₘ B).coeff j = 0 := fun j hj =>
      coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt N hB).trans_le
        (by rw [degree_eq_natDegree hB.ne_zero]; exact_mod_cast hj))
    set c := (N %ₘ B).coeff (B.natDegree - 1) with hc
    have hDegreeEqWithBot : (X * (N %ₘ B) - C c * B).natDegree ≤ B.natDegree - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [coeff_sub, coeff_X_mul, coeff_C_mul]
      by_cases hm' : m + 1 = B.natDegree
      · rw [hm', hB.coeff_natDegree, mul_one, show m = B.natDegree - 1 by omega, sub_self]
      · rw [hDegreeLeMul m (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    have hkeyImpl : aeval t (N %ₘ B) / aeval t B = algebraMap k F c * t ^ (-1 : ℤ) +
        aeval t (X * (N %ₘ B) - C c * B) / (t * aeval t B) := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, zpow_neg, zpow_one]
      field_simp
      ring
    have finsuppSingle_53 : b.1 (aeval t (X * (N %ₘ B) - C c * B) / (t * aeval t B) * derivationRatFunc k b.u t) ≤ 1 := by
      have h1 := aevalLeMax hvt _ hDegreeEqWithBot
      have h2 := withZeroBound b ht0Impl
      rw [hb] at h2
      rw [map_mul, map_div₀, map_mul, hvt, aevalEqWithZero hvt hB, div_eq_mul_inv]
      calc _ ≤ WithZero.exp ((B.natDegree - 1 : ℕ) : ℤ) *
            (WithZero.exp 1 * WithZero.exp (B.natDegree : ℤ))⁻¹ * WithZero.exp (1 - -1) :=
            mul_le_mul' (mul_le_mul' h1 le_rfl) h2
        _ = 1 := by
            rw [← WithZero.exp_add, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_add,
              ← WithZero.exp_zero]
            congr 1
            push_cast [Nat.cast_sub hn]
            ring
    rw [hkeyImpl, huHcardIdentity ht, algebraMapEqMul ht, powEqValuationIdentity ht _ _ (by omega),
      valueEqZero_67 ht _ finsuppSingle_53, hb]
    simp

end Arithmetic.CurveReduction
