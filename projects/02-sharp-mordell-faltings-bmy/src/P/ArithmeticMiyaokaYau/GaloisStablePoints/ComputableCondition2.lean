import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.LenEq
import P.ArithmeticMiyaokaYau.GaloisStablePoints.TotalDegreeLtSuccSelf

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace ComputableCondition_56

open totalDegreeLtSuccSelf

lemma rangeEqIdeal (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, primrecInProof_2 q' ≤ primrecInProof_2 q * N.factorial) ∧
      ∀ b : Fin n → AlgebraicClosureCarrier, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalLeUniv b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq hdegImpl
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, primrecInProof_2 q' ≤ primrecInProof_2 q * (N + 1).factorial) ∧
        (pderiv i q ≠ 0 → ∀ b : Fin n → AlgebraicClosureCarrier, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ evalLeUniv b q' ≠ 0) := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, by simp, fun h => (h hi).elim⟩
      · have hlt := mvPolynomialLtTotalDegree q i hi
        obtain ⟨Y, hb, hY⟩ := ih (pderiv i q) hi (by omega)
        refine ⟨Y, fun q' hq' => (hb q' hq').trans ?_, fun _ => hY⟩
        rw [Nat.factorial_succ, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [PderivMonomialNatAbsNegTheory.primrecEqTotalDegree, PderivMonomialNatAbsNegTheory.primrecEqTotalDegree, add_mul]
        exact Nat.add_le_add (hlt.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          ((PderivMonomialNatAbsNegTheory.pderivLeTotalDegree_10 i q).trans (Nat.mul_le_mul_left _ hdegImpl.le))
    choose Y hB hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun q' hq' => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hq' with rfl | h
      · exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
        exact hB i q' hi
    by_cases hg : evalLeUniv b q = 0
    · have hd : ∃ i, pderiv i q ≠ 0 := by
        by_contra hc
        push Not at hc
        have hc' := qEqMvPolynomial q hc
        rw [hc', aeval_C, eq_intCast, Int.cast_eq_zero] at hb
        exact hq (by rw [hc', hb, C_0])
      obtain ⟨i, hi⟩ := hd
      obtain ⟨q', hq', h1, h2⟩ := hY i hi b (congrFun hg i)
      exact ⟨q', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩),
        h1, h2⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hb, hg⟩

end ComputableCondition_56

theorem computableCondition_17 : ComputableCondition_56 :=
  ⟨fun a => a * (a + 1).factorial, by fun_prop, fun _ q hq =>
    ComputableCondition_56.rangeEqIdeal (primrecInProof_2 q + 1) q hq (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩

end Arithmetic.EffectiveFormImpl
