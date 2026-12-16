import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial

set_option autoImplicit false

namespace SiegelModularVarieties

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private def matrixInProof_625 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ) (χ : κ → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => if p i ∧ p j then Q i j else if i = j then χ i else 0

private lemma matrixEqMul_45 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ)
    (χ m : κ → ℝ) (i : κ) :
    (matrixInProof_625 p Q χ *ᵥ m) i =
      if p i then (Q *ᵥ fun j => if p j then m j else 0) i else χ i * m i := by
  simp only [matrixInProof_625, mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : p i
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j
    · simp [hi, hj]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · rw [ite_eq_right hi]
    simp [hi, ite_mul]

private lemma matrixEqSum_20 (p : κ → Prop) [DecidablePred p] (Q : Matrix κ κ ℝ) (χ m : κ → ℝ) :
    m ⬝ᵥ matrixInProof_625 p Q χ *ᵥ m =
      (fun j => if p j then m j else 0) ⬝ᵥ Q *ᵥ (fun j => if p j then m j else 0) +
        ∑ i, if p i then 0 else χ i * m i ^ 2 := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrixEqMul_45]
  by_cases hi : p i
  · simp only [hi, ite_true]
    ring
  · simp only [hi, ite_false]
    ring

private lemma submoduleMin {c : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (hW : submoduleInProof_3 c Q χ)
    (p : κ → Prop) [DecidablePred p] : submoduleInProof_3 (min c 1) (matrixInProof_625 p Q χ) χ := by
  obtain ⟨hs, hχ, hNormLeX, hq⟩ := hW
  have h1 : min c 1 ≤ c := min_le_left _ _
  have h2 : min c 1 ≤ 1 := min_le_right _ _
  refine ⟨?_, hχ, fun i j => ?_, fun m => ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [matrixInProof_625, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj, hij, hji, hs.apply]
  · simp only [matrixInProof_625, Matrix.of_apply]
    split_ifs with h h'
    · exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (hNormLeX i j)
    · rw [abs_of_pos (hχ i)]
      exact mul_le_of_le_one_left (hχ i).le h2
    · rw [abs_zero, mul_zero]
      exact (hχ i).le
  · rw [matrixEqSum_20]
    have hL := hq (fun j => if p j then m j else 0)
    beta_reduce at hL
    have hsplit : min c 1 * ∑ i, χ i * m i ^ 2 ≤
        c * ∑ i, χ i * (if p i then m i else 0) ^ 2 + ∑ i, if p i then 0 else χ i * m i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hx : 0 ≤ χ i * m i ^ 2 := mul_nonneg (hχ i).le (sq_nonneg _)
      by_cases hi : p i
      · simp only [hi, ite_true, add_zero]
        exact mul_le_mul_of_nonneg_right h1 hx
      · simp only [hi, ite_false]
        rw [zero_pow two_ne_zero, mul_zero, mul_zero, zero_add]
        exact mul_le_of_le_one_left hx h2
    linarith

theorem hcCardFactorial_2 : ContainsSpecialLinearCardCondition_37 := by
  intro κ _ c hc R₀ hR hκ hcR
  classical
  obtain ⟨c', b1Impl, hc', hS⟩ := cardFactorial_6 κ (min c 1) (lt_min hc one_pos) R₀ hR hκ (SiegelOptimalBounds.minLeR hcR hR.rBound_11)
  refine ⟨(((Fintype.card κ : ℝ) ^ 2 / (c * c')) ^ 2 + 1) / c, SiegelOptimalBounds.xLeAdd (k := 1) hR (by have := SiegelOptimalBounds.cardLeMinpoly 1 hκ; have := SiegelOptimalBounds.xBound_4 1 hcR; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), ?_⟩
  clear b1Impl hcR hκ hR
  intro Q χ v T ν hW hT hvImpl hzeroImpl i
  obtain ⟨-, hχ, hNormLeX, hq⟩ := id hW
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hsum : 0 ≤ ∑ j, χ j * v j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hχ j).le (sq_nonneg _)
  have residueEqZero_2 : c * ∑ j, χ j * v j ^ 2 ≤ ν := (hq v).trans hvImpl
  have hν : 0 ≤ ν := (mul_nonneg hc.le hsum).trans residueEqZero_2
  have hB : 0 ≤ ν * T / c := div_nonneg (mul_nonneg hν hT.le) hc.le
  have hbig : ∀ k, ¬ T * χ k < 1 → v k ^ 2 ≤ ν * T / c := by
    intro k hk
    push Not at hk
    have h1 : c * (χ k * v k ^ 2) ≤ ν :=
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun j _ => mul_nonneg (hχ j).le (sq_nonneg (v j))) (Finset.mem_univ k)) hc.le).trans residueEqZero_2
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg (v k)) hc.le),
      mul_le_mul_of_nonneg_left h1 hT.le]
  obtain ⟨u, hu⟩ : ∃ u : κ → ℝ, ∀ j, u j = if T * χ j < 1 then v j else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix κ κ ℝ, P = matrixInProof_625 (fun j => T * χ j < 1) Q χ := ⟨_, rfl⟩
  have hPW : submoduleInProof_3 (min c 1) P χ := hP ▸ submoduleMin hW _
  obtain ⟨hdInProof, hAs, -, hHgoal, -⟩ := hS P χ hPW
  have hAsIdealIff : ∀ j, (P *ᵥ u) j = if T * χ j < 1 then -(Q *ᵥ (v - u)) j else 0 := by
    intro j
    have hIdealGtElim : (fun k => if T * χ k < 1 then u k else 0) = u := by
      funext k
      rw [hu k]
      split_ifs <;> rfl
    rw [hP, matrixEqMul_45]
    rw [hIdealGtElim]
    by_cases hj : T * χ j < 1
    · rw [ite_eq_left hj, ite_eq_left hj, mulVec_sub, Pi.sub_apply, hzeroImpl j hj]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, hu j, ite_eq_right hj, mul_zero]
  have hdetImpl : IsUnit P.det := isUnit_iff_ne_zero.mpr hdInProof.det_pos.ne'
  have hrec : u = P⁻¹ *ᵥ (P *ᵥ u) := by
    rw [mulVec_mulVec, nonsing_inv_mul P hdetImpl, one_mulVec]
  set S : ℝ := Real.sqrt (ν * T / c) with hSdef
  have hhk : ∀ k, |(v - u) k| ≤ S := by
    intro k
    rw [Pi.sub_apply, hu k]
    by_cases hk : T * χ k < 1
    · rw [ite_eq_left hk, sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    · rw [ite_eq_right hk, sub_zero]
      exact Real.abs_le_sqrt (hbig k hk)
  have pairInProof_27 : ∀ j k, |P⁻¹ i j| * |Q j k| ≤ 1 / (c * c') := by
    intro j k
    have hA : c' * |P⁻¹ i j| ≤ (χ j)⁻¹ := by
      rw [← hAs.apply i j]
      exact hHgoal j i
    have hQ : c * |Q j k| ≤ χ j := hNormLeX j k
    have hprodImpl : (c' * |P⁻¹ i j|) * (c * |Q j k|) ≤ (χ j)⁻¹ * χ j :=
      mul_le_mul hA hQ (mul_nonneg hc.le (abs_nonneg _)) (inv_nonneg.mpr (hχ j).le)
    rw [inv_mul_cancel₀ (hχ j).ne'] at hprodImpl
    rw [le_div_iff₀ (mul_pos hc hc')]
    linarith [hprodImpl]
  have htermImpl : ∀ j k, |P⁻¹ i j| * (|Q j k| * |(v - u) k|) ≤ 1 / (c * c') * S := by
    intro j k
    rw [← mul_assoc]
    exact mul_le_mul (pairInProof_27 j k) (hhk k) (abs_nonneg _)
      (div_nonneg zero_le_one (mul_pos hc hc').le)
  have mulLeAdd : ∀ j, |(P *ᵥ u) j| ≤ ∑ k, |Q j k| * |(v - u) k| := by
    intro j
    rw [hAsIdealIff j]
    split_ifs
    · rw [abs_neg, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    · rw [abs_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hui : |u i| ≤ n ^ 2 / (c * c') * S := by
    have h1 : |u i| ≤ ∑ j, |P⁻¹ i j| * |(P *ᵥ u) j| := by
      conv_lhs => rw [hrec, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    have h2 : ∑ j, |P⁻¹ i j| * |(P *ᵥ u) j| ≤ ∑ j : κ, ∑ k : κ, 1 / (c * c') * S := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (mulLeAdd j) (abs_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => htermImpl j k
    have h3 : ∑ j : κ, ∑ k : κ, 1 / (c * c') * S = n ^ 2 / (c * c') * S := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      ring
    linarith
  have hK : 0 ≤ (n ^ 2 / (c * c')) ^ 2 * (ν * T / c) :=
    mul_nonneg (sq_nonneg _) hB
  have hgoal : (((n ^ 2 / (c * c')) ^ 2 + 1) / c) * ν * T =
      (n ^ 2 / (c * c')) ^ 2 * (ν * T / c) + ν * T / c := by
    ring
  rw [hgoal]
  by_cases hi : T * χ i < 1
  · have hvu : v i = u i := by rw [hu i, ite_eq_left hi]
    have hsq : u i ^ 2 ≤ (n ^ 2 / (c * c') * S) ^ 2 := by
      rw [← sq_abs (u i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hui 2
    rw [mul_pow, hSdef, Real.sq_sqrt hB] at hsq
    rw [hvu]
    linarith
  · linarith [hbig i hi]

end SiegelModularVarieties

