module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.RationalPointApproximation.RationalPointSteps.CastFin
import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NodupFlatMapNodupSingletonTheory

theorem expLePow {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hClosedBallMembership : 0 < X := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have e3Impl : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have h6Impl : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem zModIdentity_192 {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem matrixEqNatAbs (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, matrixInProof_31 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩
  · exact ⟨-c, by simp [matrixInProof_31], by simp⟩
  · exact ⟨0, by simp [matrixInProof_31], by omega⟩
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩

theorem numberFieldEqNatAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem matrixIdentity_312 (c : ℤ) : matrixInProof_31 ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ matrixInProof_31 ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    matrixInProof_31 ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ matrixInProof_31 ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [matrixInProof_31]

theorem dLeOne {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem matrixEqZero_45 {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    quantitativeInProof_3 f (matrixInProof_31 ((c : ℤ) : 𝓞 L)) (BinaryForms.homogeneousCoords (((c : K)) : OnePoint K)) = 0 := by
  simp [quantitativeInProof_3, matrixInProof_31, BinaryForms.homogeneousCoords]


theorem sqrtBound {k recInl R B T algebraMapInProof continuousGtFderiv isAdicCompleteSpan Hn hu subringMvPolynomial : ℝ} (hk : 3 ≤ k) (idealAbsNorm_16 : recInl = 0 ∨ 1 ≤ recInl) (recInl_5 : recInl ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (hAlgebraMapLeT : algebraMapInProof ≤ T) (hDNonneg : 0 ≤ continuousGtFderiv) (hOneBound_27 : 1 ≤ isAdicCompleteSpan) (hcard : continuousGtFderiv * isAdicCompleteSpan ≤ T)
    (hOneLeHn : 1 ≤ Hn) (hLogLeT_3 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (hAddIdentity_10 : subringMvPolynomial = (k + 2) * (R + B + T + 100)) :
    300 ≤ subringMvPolynomial ∧ k * recInl ≤ subringMvPolynomial ∧ k * B ≤ subringMvPolynomial ∧ B ≤ subringMvPolynomial ∧ algebraMapInProof ≤ subringMvPolynomial ∧ 2 * R + 1 ≤ subringMvPolynomial ∧ continuousGtFderiv ≤ subringMvPolynomial ∧
      Real.log (2 * Hn * k * recInl) ≤ subringMvPolynomial ∧ 0 ≤ Real.log (2 * Hn * k * recInl) ∧
      Real.log (2 * (Hn + hu) * (k * recInl + 1)) ≤ subringMvPolynomial ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * recInl + 1)) := by
  have hRecInlEqCastNonneg : 0 ≤ recInl := by rcases idealAbsNorm_16 with h | h <;> linarith
  have hR0Impl : 0 ≤ R := hRecInlEqCastNonneg.trans recInl_5
  have hT0Impl : 0 ≤ T := by linarith
  have hValueEqZero_15 : 0 < k := by linarith
  have hk1Impl : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have hAddIdentity_181 : subringMvPolynomial = k * A + 2 * A := by rw [hAddIdentity_10, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have hkA : k ≤ k * A := le_mul_of_one_le_right hValueEqZero_15.le (by linarith)
  have hMulEqLeMulOfOneLeLeft_15 : A ≤ k * A := le_mul_of_one_le_left (by linarith) hk1Impl
  have realInProof_105 : k * recInl ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hKLePow : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hTS : T ≤ subringMvPolynomial := by linarith
  have hCardEqBy_18 : continuousGtFderiv ≤ T := by
    have := le_mul_of_one_le_right hDNonneg hOneBound_27
    linarith
  have realInProof_46 : 0 < Hn := by linarith
  have hRecInlEqMulNonneg : 0 ≤ k * recInl := mul_nonneg hValueEqZero_15.le hRecInlEqCastNonneg
  have hX1 : 0 < k * recInl + 1 := by linarith
  have hLogHeightEqLogHeightNonneg : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases idealAbsNorm_16 with h0 | hOneLeRecInl
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos realInProof_46) hValueEqZero_15).ne' (by linarith : (0 : ℝ) < recInl).ne',
        Real.log_mul (mul_pos two_pos realInProof_46).ne' hValueEqZero_15.ne', Real.log_mul two_ne_zero realInProof_46.ne']
      have prodEqZero := Real.log_le_sub_one_of_pos hValueEqZero_15
      have mulMemToSubmodule := Real.log_le_sub_one_of_pos (show (0 : ℝ) < recInl by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases idealAbsNorm_16 with h0 | hOneLeRecInl
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hk1Impl) hOneLeRecInl)
  · have hpos : 0 < 2 * (Hn + hu) * (k * recInl + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * recInl + 1) ≤ 4 * Hn * (k * recInl + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) realInProof_46).ne' hX1.ne', Real.log_mul (by norm_num) realInProof_46.ne']
    have logLeMul : Real.log 4 ≤ 2 := by
      have e4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have mulMemToSubmodule := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem mvPolynomialEqSupport (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.fractionRingAlgebraMap P n a ∧ ((s : ℤ) : AlgebraicClosureZMod P) = w.ι P hP a := by
  refine ⟨(((w.primesZMod P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.primesInProof_2 P hP n a, w.spanIdentity_12 hP]
  · rw [w.hPrimesZModIdentity P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.primesZMod P hP (m + 1) a).val : ℕ) : AlgebraicClosureZMod P) =
        (((w.primesZMod P hP 1 a).val : ℕ) : AlgebraicClosureZMod P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.primesInProof_2 P hP (m + 1) a]
        exact (zModIdentity_192 (P : ℕ) (by omega) _).symm
    exact key n

theorem oneLeEvalIdentity {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem logLeT_3 {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [hvImpl]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact differentiableOnEqExp v

theorem cardLeAnalyticAt {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX hClosedBallMembership (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) hClosedBallMembership)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end NodupFlatMapNodupSingletonTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
