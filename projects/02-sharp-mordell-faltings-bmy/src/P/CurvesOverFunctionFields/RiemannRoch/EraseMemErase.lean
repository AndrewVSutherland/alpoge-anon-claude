import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private lemma valuationIdentityEqZero_7 (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) : P.valuationIdentity (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuationIdentityIdentity_84 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) :
    P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityEqZero_7 hC P] at h
  omega

private lemma valuationIdentityIdentity_26 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) :
    P.valuationIdentity (-a) = P.valuationIdentity a := by
  have h1 : P.valuationIdentity (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma valuationIdentityIdentity_19 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.valuationIdentity (z ^ n) = n * P.valuationIdentity z := by
  induction n with
  | zero => simp [valuationIdentityEqZero_7 hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma valuationIdentityIdentity_9 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.valuationIdentity a < P.valuationIdentity b) :
    a + b ≠ 0 ∧ P.valuationIdentity (a + b) = P.valuationIdentity a := by
  have hnb := valuationIdentityIdentity_26 hM hC P hb
  have hs : P.oneLeFinrank (P.valuationIdentity a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra hNeInProof
  have hlt : P.valuationIdentity a + 1 ≤ P.valuationIdentity (a + b) := by omega
  have hsum : P.oneLeFinrank (P.valuationIdentity a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma zNeValuationIdentity_2 (hS : PlaceValuationIdentityCondition_13) (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) {P Q : PlaceImpl k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.valuationIdentity z ∧ Q.valuationIdentity z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), valuationIdentityIdentity_84 hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), valuationIdentityIdentity_84 hM hC Q hb]
    omega

private lemma uNeValuationIdentity (hS : PlaceValuationIdentityCondition_13) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3)
    (P : PlaceImpl k F) (T : Finset (PlaceImpl k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.valuationIdentity u ∧ ∀ Q ∈ T, Q.valuationIdentity u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.oneLeFinrank 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [PlaceImpl.oneLeFinrank, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [valuationIdentityIdentity_84 hM hC P hx'.1]
    omega
  | @insert Q T hLogLePow_11 ih =>
    have hPdimT : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, hAlgebraicNumbersDivisibility, submoduleMatrix_214⟩ := ih hPdimT
    obtain ⟨z, hz, hPz, hQz⟩ := zNeValuationIdentity_2 hS hM hC hPQ
    by_cases complexInProof_11 : Q.valuationIdentity y < 0
    · refine ⟨y, hy, hAlgebraicNumbersDivisibility, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact complexInProof_11
      · exact submoduleMatrix_214 Q' hQ'
    push Not at complexInProof_11
    set N := T.sup fun Q' => (-(Q'.valuationIdentity y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have hordImpl : ∀ Q' : PlaceImpl k F, Q'.valuationIdentity (z ^ r) = (r : ℤ) * Q'.valuationIdentity z :=
      fun Q' => valuationIdentityIdentity_19 hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have hMaxIdentity_9 : Q.valuationIdentity (z ^ r) < Q.valuationIdentity y := by
      rw [hordImpl]; nlinarith
    obtain ⟨hu, hAevalEqZero_3⟩ := valuationIdentityIdentity_9 hM hA hC Q hzr hy hMaxIdentity_9
    rw [add_comm] at hu hAevalEqZero_3
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.oneLeFinrank 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [hordImpl]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [hAevalEqZero_3, hordImpl]; nlinarith
    have hyQ := submoduleMatrix_214 Q' hQ'
    by_cases hzQ : 0 ≤ Q'.valuationIdentity z
    · have hlt : Q'.valuationIdentity y < Q'.valuationIdentity (z ^ r) := by rw [hordImpl]; nlinarith
      rw [(valuationIdentityIdentity_9 hM hA hC Q' hy hzr hlt).2]
      exact hyQ
    · push Not at hzQ
      have hle : (((-(Q'.valuationIdentity y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.valuationIdentity y)).toNat) hQ')
      have hself : -(Q'.valuationIdentity y) ≤ (((-(Q'.valuationIdentity y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.valuationIdentity (z ^ r) < Q'.valuationIdentity y := by rw [hordImpl]; nlinarith
      have h := (valuationIdentityIdentity_9 hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, hordImpl]
      nlinarith

theorem eraseMemErase : PlaceConditionCondition_29 := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, hAsIdealIff, hT⟩ := uNeValuationIdentity hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, hAsIdealIff, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end Arithmetic.FunctionFieldCurves
