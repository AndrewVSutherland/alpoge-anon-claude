module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace
open Polynomial

variable {F : Type} [Field F]

private noncomputable def arithmeticRoth_126 (b a : F) (P : F[X]) : F[X] :=
  C b * P.comp (X + C 1) - C a * P

private theorem expPolySumIdentity_2 {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (a : F)
    (k : ℕ) :
    expPolySum α (fun i => arithmeticRoth_126 (α i) a (P i)) k =
      expPolySum α P (k + 1) - a * expPolySum α P k := by
  unfold expPolySum arithmeticRoth_126
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

private theorem natDegreeBound_44 (b a : F) (P : F[X]) :
    (arithmeticRoth_126 b a P).natDegree ≤ P.natDegree := by
  unfold arithmeticRoth_126
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    (natDegree_C_mul_le _ _))
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private theorem coeffEqLeadingCoeff_2 (P : F[X]) :
    (P.comp (X + C 1)).coeff P.natDegree = P.leadingCoeff := by
  have h : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← h, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    leadingCoeff_X_add_C, one_pow, mul_one]

private theorem pEqZero_43 {b a : F} (hba : b ≠ a) {P : F[X]}
    (h : arithmeticRoth_126 b a P = 0) : P = 0 := by
  have hc := congrArg (fun Q => Q.coeff P.natDegree) h
  simp only [arithmeticRoth_126, coeff_sub, coeff_C_mul, coeffEqLeadingCoeff_2,
    coeff_natDegree, coeff_zero] at hc
  have : (b - a) * P.leadingCoeff = 0 := by rw [sub_mul]; exact hc
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hba
  · exact leadingCoeff_eq_zero.mp h1

private theorem valueEqZero_1425 (a : F) {P : F[X]}
    (hP : P.natDegree = 0) : arithmeticRoth_126 a a P = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP]
  simp [arithmeticRoth_126]

private theorem natDegreeStrictBound (a : F) {P : F[X]} (hP : 0 < P.natDegree) :
    (arithmeticRoth_126 a a P).natDegree < P.natDegree := by
  have hdegImpl : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hR : P.comp (X + C 1) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdegImpl
    omega
  have hlt : (P.comp (X + C 1) - P).natDegree < P.natDegree := by
    by_cases h0 : P.comp (X + C 1) - P = 0
    · rw [h0, natDegree_zero]
      exact hP
    · refine natDegree_lt_natDegree h0 ?_
      have hd : (P.comp (X + C 1)).degree = P.degree := by
        rw [degree_eq_natDegree hR, degree_eq_natDegree (ne_zero_of_natDegree_gt hP), hdegImpl]
      have hl : (P.comp (X + C 1)).leadingCoeff = P.leadingCoeff := by
        rw [leadingCoeff, hdegImpl, coeffEqLeadingCoeff_2]
      exact hd ▸ degree_sub_lt_left hd hR hl
  have : arithmeticRoth_126 a a P = C a * (P.comp (X + C 1) - P) := by
    unfold arithmeticRoth_126
    ring
  rw [this]
  exact (natDegree_C_mul_le _ _).trans_lt hlt

private theorem natDegreeEqZero_5 [CharZero F] {P : F[X]}
    (h : P.comp (X + C 1) = P) : P.natDegree = 0 := by
  have hvalImpl : ∀ k : ℕ, P.eval (k : F) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congrArg (eval (k : F)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at hk
      rw [Nat.cast_succ, hk, ih]
  have hzeroImpl : P - C (P.eval 0) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := F))).mono ?_)
    rintro x ⟨k, rfl⟩
    simp [hvalImpl k]
  rw [sub_eq_zero.mp hzeroImpl, natDegree_C]

private theorem valueEqZero_973 [CharZero F] (N : ℕ) :
    ∀ (n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
      Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
      (∀ k < N, expPolySum α P k = 0) → ∀ i, P i = 0 := by
  induction N with
  | zero =>
    intro n α P _ _ hsum _ i
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ N ih =>
    intro n α P hα hα0 hsum hvan
    rcases n with _ | m
    · exact fun i => i.elim0
    set a := α (Fin.last m) with ha
    set Q : Fin (m + 1) → F[X] := fun i => arithmeticRoth_126 (α i) a (P i) with hQEqAdd
    have hExpPolySumIdentity_2 : ∀ k < N, expPolySum α Q k = 0 := by
      intro k hk
      rw [hQEqAdd, expPolySumIdentity_2, hvan (k + 1) (by omega), hvan k (by omega), mul_zero,
        sub_zero]
    have hNeInProof : ∀ i : Fin m, Q (Fin.castSucc i) = 0 → P (Fin.castSucc i) = 0 := by
      intro i hi
      refine pEqZero_43 (fun h => ?_) hi
      exact (Fin.castSucc_lt_last i).ne (hα h)
    rw [Fin.sum_univ_castSucc] at hsum
    by_cases hd : (P (Fin.last m)).natDegree = 0
    · have hLastIdentity : Q (Fin.last m) = 0 := valueEqZero_1425 a hd
      have hsum' : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤ N := by
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (natDegreeBound_44 _ _ _) 1
        omega
      have hAevalIdentity_25 : ∀ k < N, expPolySum (α ∘ Fin.castSucc) (Q ∘ Fin.castSucc) k = 0 := by
        intro k hk
        rw [← hExpPolySumIdentity_2 k hk]
        simp only [expPolySum, Function.comp_apply]
        rw [Fin.sum_univ_castSucc (n := m), hLastIdentity, eval_zero, zero_mul, add_zero]
      have hcs : ∀ i : Fin m, P (Fin.castSucc i) = 0 := fun i =>
        hNeInProof i (ih m _ _ (hα.comp (Fin.castSucc_injective m)) (fun i => hα0 _) hsum' hAevalIdentity_25 i)
      have h0 := hvan 0 (Nat.succ_pos N)
      simp only [expPolySum] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [hcs, eval_zero, Finset.sum_const_zero, zero_add, pow_zero,
        mul_one, Nat.cast_zero] at h0
      have hlast : P (Fin.last m) = 0 := by
        rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, h0, map_zero]
      intro i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hcs i
    · exfalso
      have hNatDegreeEqBy_3 : ∑ i, ((Q i).natDegree + 1) ≤ N := by
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (natDegreeBound_44 _ _ _) 1
        have h2 : (Q (Fin.last m)).natDegree < (P (Fin.last m)).natDegree :=
          natDegreeStrictBound a (Nat.pos_of_ne_zero hd)
        omega
      have hAevalGtElim := ih (m + 1) α Q hα hα0 hNatDegreeEqBy_3 hExpPolySumIdentity_2 (Fin.last m)
      have hfix : (P (Fin.last m)).comp (X + C 1) = P (Fin.last m) := by
        have : C a * ((P (Fin.last m)).comp (X + C 1) - P (Fin.last m)) = 0 := by
          rw [← hAevalGtElim, hQEqAdd]
          simp only [arithmeticRoth_126]
          ring
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (C_eq_zero.mp h1) (hα0 _)
        · exact sub_eq_zero.mp h1
      exact hd (natDegreeEqZero_5 hfix)

theorem arithmeticRoth_50 : CharZeroInjectiveCondition_2 := by
  intro F _ _ N n α P hα hα0 hsum hvan
  exact valueEqZero_973 N n α P hα hα0 hsum hvan

end Arithmetic.Roth.Subspace
