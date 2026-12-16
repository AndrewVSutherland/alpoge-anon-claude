import P.NumberFieldHouses.SlopeTwoReduction.Count

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One.AbsAddThreeMonomialSingleAddTheory
open MvPolynomial modularFormCard Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

theorem addLeLog {r : ℕ} (f : FrameTopSideSideData r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem expBoundMembership {r : ℕ} (q : IhCases r) : 0 < expBound r q ∧ expBound r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem addLtCard (t : ℕ) : 324 ≤ cellInProof t ^ 2 ∧
    submoduleInProof_26 (sizeDepthFactorial 3 (computableGt_3 t)) * computableGt_3 t ≤ totalDegreeNatDegree (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ∧
    totalDegreeNatDegree (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ≤ submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ∧
    1 ≤ submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ∧
    20 * cellInProof t ^ 2 * submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ≤ transcendentalEqFinrank t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ cellInProof t by unfold cellInProof maxCandidateOrder; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold submoduleMaxBeta_4 totalDegreeNatDegree submoduleInProof_26 arithmeticMonicCondition
  exact Nat.succ_le_of_lt (by positivity)

theorem powBoundInProof_600 (t : ℕ) : 20 * cellInProof t ^ 2 ≤ transcendentalEqFinrank t :=
  (Nat.le_mul_of_pos_right _ (addLtCard t).2.2.2.1).trans (addLtCard t).2.2.2.2

theorem finsuppBound (t : ℕ) (q : IhCases (cellInProof t)) : 0 < expBound (cellInProof t) q ∧ expBound (cellInProof t) q ≤ transcendentalEqFinrank t := by
  have h₁ := expBoundMembership q
  have h₂ := powBoundInProof_600 t
  have h₃ := (addLtCard t).1
  omega

theorem computableGtBound_3 (t : ℕ) : submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ≤ transcendentalEqFinrank t :=
  (Nat.le_mul_of_pos_left _ (by have := (addLtCard t).1; omega)).trans (addLtCard t).2.2.2.2

theorem subBound_2 (t : ℕ) (f : FrameTopSideSideData (cellInProof t)) : f.mvPolynomialInProof_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) ≤ transcendentalEqFinrank t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := addLtCard t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (addLeLog f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem monomialLeOne_2 {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem isFormGtEval_3 (t : ℕ) (q : IhCases (cellInProof t)) {n : ℕ} (hn : n ≤ transcendentalEqFinrank t) :
    IsFormImpl (transcendentalEqFinrank t) (expBound (cellInProof t)) (X q ^ n) (n * expBound (cellInProof t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (monomialLeOne_2 _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (finsuppBound t q).2

theorem isFormExpBound (t : ℕ) (f : FrameTopSideSideData (cellInProof t)) :
    IsFormImpl (transcendentalEqFinrank t) (expBound (cellInProof t)) f.hNeBoundedDegree (f.expBound 2 + 1) := by
  have h₁ := powBoundInProof_600 t
  have h₂ := (addLtCard t).1
  have h₃ := addLeLog f
  have h₄ : f.expBound 2 ≤ 12 * cellInProof t ^ 2 + 9 := (expBoundMembership (.inr (f, 2))).2
  have hw : f.e * f.expBound 0 + f.expBound 1 = f.expBound 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show cellInProof t * 1 + 2 = cellInProof t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.hNeBoundedDegree = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-pNeNatDegree f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [FrameTopSideSideData.hNeBoundedDegree, aevalNeIdeal, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have oneLeExpExp : |-pNeNatDegree f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [pNeNatDegree]
  have hdegImpl : ∀ (x y : IhCases (cellInProof t)) (i : ℕ) (c : ℤ), i + 1 ≤ transcendentalEqFinrank t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ transcendentalEqFinrank t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : IhCases (cellInProof t)) (i : ℕ) (c : ℤ), i * expBound (cellInProof t) x + expBound (cellInProof t) y = f.expBound 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (expBound (cellInProof t)) (f.expBound 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (hdegImpl _ _ _ _ (by omega)) (hdegImpl _ _ _ _ (by omega)))) (hdegImpl _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (monomialLeOne_2 _ a (by simp))
    (monomialLeOne_2 _ a oneLeExpExp)) (monomialLeOne_2 _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ transcendentalEqFinrank t by omega))

end Arithmetic.Flat.One.AbsAddThreeMonomialSingleAddTheory
