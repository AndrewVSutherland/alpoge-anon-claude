module
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open MvPolynomial Arithmetic.IntegerPointCounting.TopIntSmulSubData

namespace MvPolynomialMvPolynomialCondition_9

theorem natDegreeEqMax {f g : Polynomial ℚ} (hf : 0 ≤ f.leadingCoeff)
    (hg : 0 ≤ g.leadingCoeff) :
    (f + g).natDegree = max f.natDegree g.natDegree ∧ 0 ≤ (f + g).leadingCoeff := by
  rcases eq_or_ne f 0 with rfl | rEqZero
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hg0
  · simpa using hf
  have hf' : 0 < f.leadingCoeff := lt_of_le_of_ne hf (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 rEqZero))
  have hg' : 0 < g.leadingCoeff := lt_of_le_of_ne hg (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hg0))
  rcases lt_trichotomy f.natDegree g.natDegree with h | h | h
  · refine ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h)]
    exact hg
  · have hNeInProof : f.leadingCoeff + g.leadingCoeff ≠ 0 := (add_pos hf' hg').ne'
    have hdegImpl : f.degree = g.degree := by
      rw [Polynomial.degree_eq_natDegree rEqZero, Polynomial.degree_eq_natDegree hg0, h]
    refine ⟨?_, ?_⟩
    · have hsum := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero hNeInProof
      rw [hdegImpl, max_self] at hsum
      rw [Polynomial.natDegree_eq_of_degree_eq hsum, h, max_self]
    · rw [Polynomial.leadingCoeff_add_of_degree_eq hdegImpl hNeInProof]
      exact (add_pos hf' hg').le
  · refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree h)]
    exact hf

theorem natDegreeIdentity_26 (f : Polynomial ℚ) :
    (f ^ 2).natDegree = 2 * f.natDegree ∧ 0 ≤ (f ^ 2).leadingCoeff := by
  refine ⟨Polynomial.natDegree_pow f 2, ?_⟩
  rw [Polynomial.leadingCoeff_pow]
  exact sq_nonneg _

theorem natDegreeEqZero_2 {u : Fin 3 → Polynomial ℚ} {a : ℚ}
    (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = Polynomial.C a) (i : Fin 3) : (u i).natDegree = 0 := by
  obtain ⟨d0, analyticAtInProof⟩ := natDegreeIdentity_26 (u 0)
  obtain ⟨d1, l1⟩ := natDegreeIdentity_26 (u 1)
  obtain ⟨d2, l2Impl⟩ := natDegreeIdentity_26 (u 2)
  obtain ⟨hMvPolynomialNeZero, hInjectiveDistinct⟩ := natDegreeEqMax analyticAtInProof l1
  obtain ⟨hFinSumFinEquiv_2, -⟩ := natDegreeEqMax hInjectiveDistinct l2Impl
  rw [h, Polynomial.natDegree_C, hMvPolynomialNeZero, d0, d1, d2] at hFinSumFinEquiv_2
  fin_cases i <;> simp <;> omega

theorem aevalIdentity_650 (p : Fin (2 + 10) → Polynomial ℚ) (z : Fin 4 → ℚ)
    (f : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval p (rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) f)) =
      aeval (Sum.elim (fun j => Polynomial.C (z j)) (fun l => p (finSumFinEquiv l))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n h =>
    simp only [map_mul, h]
    congr 1
    cases n <;> simp

end MvPolynomialMvPolynomialCondition_9

theorem polynomialFinSumFinEquiv : MvPolynomialMvPolynomialCondition_9 := by
  rintro c m x₀ H y ⟨p, ⟨i, hi⟩, -, hF⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2 ⊕ Fin 10 → Polynomial ℚ, p = fun i => q (finSumFinEquiv.symm i) :=
    ⟨fun l => p (finSumFinEquiv l), by simp⟩
  have heq : ∀ k, aeval (Sum.elim (fun j => Polynomial.C (arithmeticInProof_106 m x₀ j)) q) (mvPolynomialInProof_239 c k) = 0 := by
    intro k
    have h := hF _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    rw [MvPolynomialMvPolynomialCondition_9.aevalIdentity_650] at h
    simpa using h
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  have h4 := heq 4
  have h5 := heq 5
  have h6Impl := heq 6
  have h7 := heq 7
  have h8Impl := heq 8
  have h9Impl := heq 9
  simp [mvPolynomialInProof_239, arithmeticInProof_106] at h0 h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl
  have hu : ∀ j, (q (mvPolynomialInProof_208 c j)).natDegree = 0 :=
    MvPolynomialMvPolynomialCondition_9.natDegreeEqZero_2 (u := fun j => q (mvPolynomialInProof_208 c j)) (a := m)
      (by rw [map_natCast]; linear_combination h0)
  choose a ha using fun j => Polynomial.natDegree_eq_zero.1 (hu j)
  have ha0 := ha 0
  have ha1Impl := ha 1
  have ha2Impl := ha 2
  have hc : ∀ l, ∃ b : ℚ, Polynomial.C b = q l := by
    rintro (l | k)
    · fin_cases c <;> fin_cases l <;> simp [mvPolynomialInProof_208] at ha0 ha1Impl ha2Impl ⊢ <;>
        first | exact ⟨_, ha0⟩ | exact ⟨_, ha1Impl⟩ | exact ⟨_, ha2Impl⟩
    · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue]
      · fin_cases c <;> simp [mvPolynomialInProof_208] at ha0 ha1Impl ha2Impl ⊢ <;>
          first | exact ⟨_, ha0⟩ | exact ⟨_, ha1Impl⟩ | exact ⟨_, ha2Impl⟩
      · exact ⟨a 0 - x₀ 0, by simp only [map_sub, map_intCast]; linear_combination ha 0 - h1⟩
      · exact ⟨a 1 - x₀ 1, by simp only [map_sub, map_intCast]; linear_combination ha 1 - h2⟩
      · exact ⟨a 2 - x₀ 2, by simp only [map_sub, map_intCast]; linear_combination ha 2 - h3⟩
      · exact ⟨a 0 + 1, by simp only [map_add, map_one]; linear_combination ha 0 - h4⟩
      · exact ⟨a 1 + 1, by simp only [map_add, map_one]; linear_combination ha 1 - h5⟩
      · exact ⟨a 2 + 1, by simp only [map_add, map_one]; linear_combination ha 2 - h6Impl⟩
      · exact ⟨a 0 - x₀ 0 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 0 - h7⟩
      · exact ⟨a 1 - x₀ 1 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 1 - h8Impl⟩
      · exact ⟨a 2 - x₀ 2 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 2 - h9Impl⟩
  obtain ⟨b, hb⟩ := hc (finSumFinEquiv.symm i)
  simp only [← hb, Polynomial.natDegree_C] at hi
  exact lt_irrefl 0 hi

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
