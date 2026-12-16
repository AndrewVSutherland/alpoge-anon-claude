import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2
import P.NumberFieldHouses.IdealNormBounds.FinrankFinrankPos
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace NumberFieldMvPolynomialCondition_36

theorem rangeCoeffEqCoeff {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : rangeCoeff G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [rangeCoeff, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeInProof
    have hdegImpl : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hNeInProof
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem logBound_61 (s : ℤ) : Real.log |(s : ℝ)| ≤ intLogHeight s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [intLogHeight]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [intLogHeight, max_eq_right this]

theorem logIdentity_9 {s : ℤ} (hs : s ≠ 0) : intLogHeight s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [intLogHeight, max_eq_right this]

theorem powIdentity_502 (d q r : ℕ) : ∃ P M : ℝ,
    (arithmeticInProof_8 d q r : ℝ) = P + M + arithmeticAbelianHeights_7 d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have h6Impl : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right h6Impl (by positivity)
  have h8Impl : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have h9Impl : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have h10Impl : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have h11Impl : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ncardInProof_6 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have hr4 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hPowEqOneLePow_37 : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, ncardInProof_6, ?_, ?_,
    ?_⟩
  · unfold arithmeticInProof_8
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left hr4 hd]
  · nlinarith [mul_le_mul_of_nonneg_left hPowEqOneLePow_37 hd]

end NumberFieldMvPolynomialCondition_36

open NumberFieldMvPolynomialCondition_36 in
theorem powIdentityFinrank : NumberFieldMvPolynomialCondition_36 := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, ncardInProof_6, hM0Impl, hM1, varsX_2⟩ := powIdentity_502 (finrank ℚ F) q r
  have hL : 1 ≤ logDiscr F := oneLeLogDiscr_2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ arithmeticAbelianHeights_7 (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have hqnImpl : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg hq0Impl hn.le
  have hPowEqMulNonneg_8 : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have algebraMapInProof_150 : (0 : ℝ) ≤ finrank ℚ F * logDiscr F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have hLogIdentity_304 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have hLogLeAdd_2 : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have logInProof_150 : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left hLogIdentity_304 hq0Impl
    linarith
  have hCBound_2 : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) =
      P * logDiscr F + M * logDiscr F + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F + (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * logDiscr F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * logDiscr F ≤ M * logDiscr F := mul_le_mul_of_nonneg_right hM0Impl (by linarith)
  have extInProof_7 : (finrank ℚ F : ℝ) * r * logDiscr F ≤ M * logDiscr F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have extInProof_9 : (finrank ℚ F : ℝ) * r ^ 4 * logDiscr F ≤ M * logDiscr F := mul_le_mul_of_nonneg_right varsX_2 (by linarith)
  have hFinrankEqMulNonneg_7 : 0 ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F := mul_nonneg hbc (by linarith)
  have hltImpl : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * logDiscr F := le_mul_of_one_le_right hn.le hL
  have hFinrankIdentity_51 : (finrank ℚ F + q + 1 + 1 : ℝ) * logDiscr F ≤ P * logDiscr F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlowImpl : (finrank ℚ F : ℝ) * logDiscr F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.infinitePlaceAbcStatement (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.coeffNeZero_4 hR.hRangeDistinct.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [logIdentity_9 hR.hRangeDistinct.1]
    have := mul_le_mul_of_nonneg_left hR.algebraMapInProof_17 hr0
    linarith
  ·
    have := hR.hLogLeFinrank_2
    rw [logIdentity_9 hR.hRangeDistinct.2.1]
    linarith
  ·
    have h1 := hR.hLogBound_24
    have h2 := hR.hLogLeFinrank
    rw [logIdentity_9 hR.hRangeDistinct.2.2.1]
    linarith
  ·
    have h1 := (finrankBoundFinrankNonneg F (rangeCoeff (R.natDegreeIdentity G) 0 1) R.rangeInProof_26).1
    have h2 : varLocalHeight (rangeCoeff (R.natDegreeIdentity G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [rangeCoeffEqCoeff hR.evalDistinct_2]
      exact hR.coeff _
    have h3 := hR.hRangeBound
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold NumberFieldNumDenBetaData.rangeCoeffRange
    linarith
  ·
    have := hR.hNumLeAbcStatement
    linarith
  ·
    have := hR.hDenLeAbcStatement
    linarith
  ·
    have hsum := infinitePlaceEqNormFinrank R.num hnum
    have hmult := infinitePlaceEqFinrank_4 (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((a : F) / b) - finrank ℚ F * logDiscr F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.infinitePlaceAbcStatement w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hmult, hsum] at hle
    have h2 := logBound_61 (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (AbcStatement.ht ((a : F) / b) - arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B)) ≤
        (finrank ℚ F : ℝ) * (AbcStatement.ht ((a : F) / b) - finrank ℚ F * logDiscr F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold normFinrank at hle
    linarith

end Arithmetic.BinaryForms
