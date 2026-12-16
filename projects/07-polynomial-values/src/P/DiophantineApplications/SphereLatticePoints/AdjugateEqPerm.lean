module

public import P.DiophantineApplications.SphereLatticePoints.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open MvPolynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.IntegerPointCounting.FramesImpl

namespace EndConditionMvPolynomialCondition


def inrInProof_14 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def inrInProof_30 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def inrInProof_35 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def adjugateEqPerm (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem mvPolynomialEqInl_4 (c : Fin 3) (t : Fin 2) : mvPolynomialInProof_208 c (memMap c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem mvPolynomialIdentity_384 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : elimMemMap c x x₀ (mvPolynomialInProof_208 c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [elimMemMap, mvPolynomialInProof_208, memMap]

theorem inrEqAdd_4 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : elimMemMap c x x₀ (inrInProof_14 i) = x i + 1 := by
  fin_cases i <;> simp [elimMemMap, inrInProof_14]

theorem inrEqSub_3 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : elimMemMap c x x₀ (inrInProof_30 i) = x i - x₀ i := by
  fin_cases i <;> simp [elimMemMap, inrInProof_30]

theorem inrEqAdd_6 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    elimMemMap c x x₀ (inrInProof_35 i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [elimMemMap, inrInProof_35]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem inrEqMvPolynomial_2 (h : EndCondition (mvPolynomialInProof_239 c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (inrInProof_14 i) = v s (mvPolynomialInProof_208 c i) ∧ v s (inrInProof_30 i) = v s (mvPolynomialInProof_208 c i) ∧
      v s (inrInProof_35 i) = v s (mvPolynomialInProof_208 c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have e3Impl := h.2.2.2 s 3
  have e4 := h.2.2.2 s 4; have e5 := h.2.2.2 s 5; have e6 := h.2.2.2 s 6
  have e7Impl := h.2.2.2 s 7; have e8 := h.2.2.2 s 8; have intermediateFieldIndepConditionMap := h.2.2.2 s 9
  simp [mvPolynomialInProof_239, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 e3Impl e4 e5 e6 e7Impl e8 intermediateFieldIndepConditionMap
  fin_cases i <;> simp [inrInProof_14, inrInProof_30, inrInProof_35] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem aevalEqZero_46 (h : EndCondition (mvPolynomialInProof_239 c) z X v) (s : Fin 2) :
    ∑ i, X (mvPolynomialInProof_208 c i) * v s (mvPolynomialInProof_208 c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [mvPolynomialInProof_239, mvPolynomialInProof_208, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem memMapIdentity (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (transcendentalAlgebraMap_9 : ∀ s t, d s (memMap c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    adjugateEqPerm d (memMap k 0) (memMap k 1) * y c = y k ∨ adjugateEqPerm d (memMap k 0) (memMap k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have oneMulMulOne := transcendentalAlgebraMap_9 0 0
  have aIdentity_3 := transcendentalAlgebraMap_9 0 1
  have mulOneMonomialIdentityGt := transcendentalAlgebraMap_9 1 0
  have hPowEqLeTrans_20 := transcendentalAlgebraMap_9 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [memMap] at oneMulMulOne aIdentity_3 mulOneMonomialIdentityGt hPowEqLeTrans_20 ⊢ <;>
    simp only [adjugateEqPerm, oneMulMulOne, aIdentity_3, mulOneMonomialIdentityGt, hPowEqLeTrans_20] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem matrixDetEqMul_2 (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    matrixDet_3 X v ![p, q] = adjugateEqPerm d i j / (X p * X q) := by
  simp [matrixDet_3, Matrix.det_fin_two, hp, hq, adjugateEqPerm]
  ring



theorem logEqNatAbs_2 {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem primesEqLog_4 {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (logEqNatAbs_2 hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have differentiableOnEqExp : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← differentiableOnEqExp, Nat.cast_natAbs, Int.cast_abs]

theorem logBound_584 (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : arithmeticInProof_14 x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [arithmeticInProof_14, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have hPowIdentity_327 : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have differentiableOnEqExp := Real.log_le_log (by exact_mod_cast hm) hPowIdentity_327
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at differentiableOnEqExp
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at differentiableOnEqExp
  linarith


theorem matrixDetNeLog {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (aevalInProof_80 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (inrInProof_30 i) = d s i ∧ v s (inrInProof_35 i) = d s i) {i j : Fin 3}
    (hD : adjugateEqPerm d i j = 1 ∨ adjugateEqPerm d i j = -1) :
    ∃ I, matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (elimMemMap c x x₀ p : ℚ) ≠ 0 ∧
      |((elimMemMap c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨inrInProof_35 i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [inrEqAdd_6, h]; norm_num
      · rw [inrEqAdd_6, h]; norm_num; exact hρ
    · refine ⟨inrInProof_30 i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [inrEqSub_3]; exact_mod_cast h
      · rw [inrEqSub_3, Rat.cast_intCast]; exact aevalInProof_80 i
  obtain ⟨p, hp, hp0, hPrimeDivisibilityPull⟩ := entry i
  obtain ⟨p', hp', hConstantCoeffEqZero_3, hHpEntry⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [matrixDetEqMul_2 _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 hConstantCoeffEqZero_3)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [matrixDetEqMul_2 _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((adjugateEqPerm d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((elimMemMap c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((elimMemMap c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hConstantCoeffEqZero_3)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((elimMemMap c x x₀ p : ℚ) : ℝ)| * |((elimMemMap c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul hPrimeDivisibilityPull hHpEntry hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem matrixDetNePadicNorm {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (mvPolynomialInProof_208 c i) = d s i ∧ v s (inrInProof_14 i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : adjugateEqPerm d i j * x c = x k ∨ adjugateEqPerm d i j * x c = -x k) :
    ∃ J, matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (elimMemMap c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (elimMemMap c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨inrInProof_14 i, fun s => (hcols s i).2, ?_⟩
      rw [inrEqAdd_4, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨mvPolynomialInProof_208 c i, fun s => (hcols s i).1, by rw [mvPolynomialIdentity_384, padicNorm.int_eq_one_iff]; exact h⟩
  have hNeInProof : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have hk1Impl : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have hMatrixGt : padicNorm q (adjugateEqPerm d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact hk1Impl
    · rw [padicNorm.neg]; exact hk1Impl
  have hm0 : adjugateEqPerm d i j ≠ 0 := fun h0 => by simp [h0] at hMatrixGt
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', hEvalIdentity_7⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [matrixDetEqMul_2 _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (hNeInProof _ hp1) (hNeInProof _ hEvalIdentity_7))
  · intro s
    fin_cases s
    · exact hp1
    · exact hEvalIdentity_7
  · rw [matrixDetEqMul_2 _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, hEvalIdentity_7, mul_one, div_one]
    exact hMatrixGt

theorem logIdentity_157 (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end EndConditionMvPolynomialCondition

open EndConditionMvPolynomialCondition in
theorem hnormHcont : EndConditionMvPolynomialCondition := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax aevalInProof_80 v hvImpl
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (mvPolynomialInProof_208 c i) with hd
  have transcendentalAlgebraMap_9 : ∀ s t, d s (memMap c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, mvPolynomialEqInl_4]
    exact hvImpl.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, mvPolynomialIdentity_384] using aevalEqZero_46 hvImpl s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [arithmeticInProof_14, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (mvPolynomialInProof_208 c i) = d s i ∧ v s (inrInProof_14 i) = d s i ∧ v s (inrInProof_30 i) = d s i ∧
      v s (inrInProof_35 i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := inrEqMvPolynomial_2 hvImpl s i
    exact ⟨rfl, h1, h2, h3⟩
  have hDrestrict := memMapIdentity c (fun i => (x i : ℚ)) d transcendentalAlgebraMap_9 hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : adjugateEqPerm d (memMap c 0) (memMap c 1) = 1 ∨ adjugateEqPerm d (memMap c 0) (memMap c 1) = -1 := by
    rcases hDrestrict with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := matrixDetNeLog hρ aevalInProof_80 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (elimMemMap c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra hallImpl
      push Not at hallImpl
      have h1 : (q : ℤ) ∣ univGcd x := Finset.dvd_gcd fun k _ => hallImpl k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := memMapIdentity c (fun i => (x i : ℚ)) d transcendentalAlgebraMap_9 hsum k
    exact matrixDetNePadicNorm q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b hb0Impl hfinInProof hNormIdentity_11 using hprime
  refine ⟨I, b, hI0, hb0Impl, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (elimMemMap c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (hfinInProof q s)
  have htermImpl : ∀ q : Nat.Primes, Real.log ((padicNorm q (matrixDet_3 (fun l => (elimMemMap c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => logIdentity_157 q hc' (hNormIdentity_11 q)
  simp only [logMatrixDet, hnot, and_false, ite_false, sub_zero, htermImpl]
  rw [primesEqLog_4 hc]
  have := logBound_584 x c m hm hnorm hmax hc
  linarith

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
