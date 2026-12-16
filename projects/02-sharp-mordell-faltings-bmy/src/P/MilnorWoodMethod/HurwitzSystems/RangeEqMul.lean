import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory_2
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma sublistInProof (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (cardEqPos ε v l).2.Sublist l
  | _, [] => by simp [cardEqPos]
  | v, i :: l => by
    unfold cardEqPos
    split_ifs
    · exact (sublistInProof ε _ l).cons_cons i
    · exact (sublistInProof ε v l).cons i

private lemma gIdentity_7 (hN : MvPolynomialHouseExpHouseData) (g : Order.DualNumberInProof d) : KillingFormToSubmoduleCondition (existsNumberFieldFinrank g) ∧ matrixNeNatAbs (existsNumberFieldFinrank g) = g :=
  Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g) (hN d g).exists

private lemma lIdentity_8 (hN : MvPolynomialHouseExpHouseData) {g : Order.DualNumberInProof d} {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) (hw : matrixNeNatAbs l = g) :
    existsNumberFieldFinrank g = l :=
  (hN d g).unique (gIdentity_7 hN g) ⟨hl, hw⟩

private lemma polynomialIdentityEqOne {a b : Fin d} (h : a < b) : polynomialIdentity_2 (some a) (some b) = 1 := by
  simp only [polynomialIdentity_2]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma addIdentity_949 : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → toFunInvFun l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [toFunInvFun]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := addIdentity_949 (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [toFunInvFun, List.length_cons] at ih ⊢
    rw [polynomialIdentityEqOne hab]
    push_cast at ih ⊢
    omega

private lemma pairwiseStrictBound (hN : MvPolynomialHouseExpHouseData) (hW : ForAllDataGenCondition) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (existsNumberFieldFinrank (endInProof_2 ε w (cardLeAdd S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (sublistInProof ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have hdel : endInProof_2 ε w (cardLeAdd S) = matrixNeNatAbs (cardEqPos ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [hdel, lIdentity_8 hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem rangeEqMul_5 (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (hBC : ForAllDataIccCondition)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (inlInr : 0 < N) (h1 : endInProof_2 ε v (cardLeAdd S ^ N) = 1)
    (hminImpl : ∀ j, 0 < j → j < N → endInProof_2 ε v (cardLeAdd S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ j)) (cardLeAdd S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, endInProof_2 ε w (g * h) = endInProof_2 ε w g * endInProof_2 ε (subalgebraMatrixInl ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have hOrderEqLIdentity : existsNumberFieldFinrank (1 : Order.DualNumberInProof (d + 2)) = [] := lIdentity_8 hN (by simp [KillingFormToSubmoduleCondition]) (by simp [matrixNeNatAbs])
  have hlen : ∀ w, endInProof_2 ε w (cardLeAdd S) ≠ 1 →
      epsilonInProof (endInProof_2 ε w (cardLeAdd S)) = ((existsNumberFieldFinrank (endInProof_2 ε w (cardLeAdd S))).length : ℤ) - 1 := by
    intro w hw
    have hNeInProof : existsNumberFieldFinrank (endInProof_2 ε w (cardLeAdd S)) ≠ [] := by
      intro h
      apply hw
      rw [← (gIdentity_7 hN (endInProof_2 ε w (cardLeAdd S))).2, h]
      simp [matrixNeNatAbs]
    have := addIdentity_949 _ (pairwiseStrictBound hN hW ε S w) hNeInProof
    show toFunInvFun (existsNumberFieldFinrank _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, hOrderEqLIdentity]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact hminImpl j (by omega) (by omega))
    have hsplit : endInProof_2 ε v (cardLeAdd S ^ (n + 1 + 1)) =
        endInProof_2 ε v (cardLeAdd S ^ (n + 1)) * endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ (n + 1))) (cardLeAdd S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have hNeInProof : endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ (n + 1))) (cardLeAdd S) ≠ 1 := by
      intro h
      exact hminImpl (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ hNeInProof] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory_2
