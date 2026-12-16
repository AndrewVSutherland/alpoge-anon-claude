module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {g M : ℕ}

private lemma mulEqAdd_97 (hM : 0 < M) {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) (s : ArithmeticAbelianHeightsCarrier m) (j : Fin g) :
    (M : ℚ) * elimInProof_44 n s j =
      (((M : ℤ) * n s j + (((elimInProof_41 s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [elimInProof_44]
  push_cast
  field_simp

private lemma sumIdentity_389 (hM : 0 < M) {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) :
    expElim n = expInProof_17 M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((elimInProof_41 s).1 j : ℕ) : ℤ)) *
        (((elimInProof_41 s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, elimInProof_44 n s j * (((elimInProof_41 s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((elimInProof_41 s).1 j : ℕ) : ℤ)) *
        (((elimInProof_41 s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := mulEqAdd_97 hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [expElim, hq, expInProof_17, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma sumIdentitySubfieldMem (hM : 0 < M) {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) : expElim n ∈ subfieldInProof_15 M := by
  rw [sumIdentity_389 hM]
  exact Subfield.zpow_mem (subfieldInProof_15 M)
    (Subfield.subset_closure (Set.mem_singleton (expInProof_17 M 1))) _

private lemma isSymmInProof_22 {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) : (matrixInProof_267 n).IsSymm := by
  ext j k
  simp [matrixInProof_267, Matrix.sum_apply, mul_comm]

private lemma denEqOne_5 (hM : 0 < M)
    {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * matrixInProof_267 n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixInProof_267 n j k =
      ((∑ s, ((M : ℤ) * n s j + (((elimInProof_41 s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((elimInProof_41 s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [matrixInProof_267, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := mulEqAdd_97 hM n s j
    have hk := mulEqAdd_97 hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma denEqOne_6 (hM : 0 < M)
    {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ} (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * isRightElim n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * isRightElim n j =
      ((∑ s : ArithmeticAbelianHeightsCarrier m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((elimInProof_41 s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [isRightElim, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := mulEqAdd_97 hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem subsetToSubtype : MatrixSubfieldCondition_2 g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ | matrixInProof_267 n = A ∧ isRightElim n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ //
      matrixInProof_267 n = A ∧ isRightElim n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ //
      matrixInProof_267 n = A ∧ isRightElim n = v}
  refine ⟨?_, fun hNeInProof => ?_⟩
  · rw [matrixExpElim, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => sumIdentitySubfieldMem hM n.1
  · obtain ⟨n, hA, hvImpl⟩ : ∃ n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ,
        matrixInProof_267 n = A ∧ isRightElim n = v := by
      by_contra h
      apply hNeInProof
      have : IsEmpty {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ //
          matrixInProof_267 n = A ∧ isRightElim n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [matrixExpElim, tsum_empty]
    subst hA hvImpl
    exact ⟨isSymmInProof_22 n, denEqOne_5 hM n,
      denEqOne_6 hM n⟩

end Arithmetic.AbelianHeights
