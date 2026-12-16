import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem addNeValuationIdentity_6 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (P : PlaceImpl k F) {a b : F}
    (ha : a ≠ 0) (hb : P.oneLeFinrank (P.valuationIdentity a + 1) b) : a + b ≠ 0 ∧ P.valuationIdentity (a + b) = P.valuationIdentity a := by
  have hgeImpl : P.oneLeFinrank (P.valuationIdentity a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.leTransInProof (by omega) hb)
  have hNeInProof : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.valuationIdentityIdentity_6 hM] at h
      omega
  refine ⟨hNeInProof, le_antisymm ?_ ((P.valuationIdentityIff hNeInProof).mp hgeImpl)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.oneLeFinrank (P.valuationIdentity a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.subEqAddNeg hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem existsPowNeZeroValuationIdentity (hU : PlaceValuationIdentityCondition_14) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (S : Finset (PlaceImpl k F)) (P : PlaceImpl k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.oneLeFinrank m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.oneLeFinrank m z := by
  obtain ⟨u, hu0, huP, hCastRingHomEqMvPolynomial⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have hMStrictBound_2 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.valuationIdentity u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.valuationIdentity u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := addNeValuationIdentity_6 hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.valuationIdentityIffExp hM, P.orderIdentity_3 hM hu0]; omega))
  rw [P.valuationIdentityIffExp hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.valuationIdentityIdentity_2 hM (neg_ne_zero.mpr hw0) h1P.1, P.valuationIdentityIdentity_6 hM, h1P.2, P.orderIdentity_3 hM hu0]
    push_cast at hMStrictBound_2 ⊢
    omega
  · intro Q hQ hQP
    have hMLeIntermediateField : ((m + 1 : ℕ) : ℤ) * Q.valuationIdentity u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.valuationIdentity u ≤ -1 by have := hCastRingHomEqMvPolynomial Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have hLeTransIdentity_54 := addNeValuationIdentity_6 hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.valuationIdentityIffExp hM, Q.orderIdentity_3 hM hu0]; omega))
    rw [add_comm] at hLeTransIdentity_54
    refine Or.inr ?_
    rw [Q.valuationIdentityIdentity_2 hM one_ne_zero hLeTransIdentity_54.1, Q.valuationIdentityIffExp hM, hLeTransIdentity_54.2, Q.orderIdentity_3 hM hu0]
    push_cast at hMLeIntermediateField ⊢
    omega

theorem valuationIdentityNatAbs : PlaceConditionCondition_9 := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.valuationIdentity (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.valuationIdentity (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.valuationIdentity (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.valuationIdentity (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.valuationIdentity (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.valuationIdentity (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.valuationIdentity (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.valuationIdentity (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.valuationIdentity (h Q) ≤ ((n P - P.valuationIdentity (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z hz1Impl hz2 using fun P (hP : P ∈ S) => existsPowNeZeroValuationIdentity hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.sumMembership hA S _ _ (fun Q hQ => ?_)
  have hzQ : P.oneLeFinrank m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact hz1Impl Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.leTransInProof (hm P hP Q hQ) (P.algebraMapInProof_3 hM hzQ (Or.inr le_rfl))

end Arithmetic.FunctionFieldCurves
