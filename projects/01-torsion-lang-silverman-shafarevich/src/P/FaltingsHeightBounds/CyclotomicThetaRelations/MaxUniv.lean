module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights

variable {g M : ℕ}

private lemma matrixEqElim_7 {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) (j : Fin g) :
    matrixInProof_267 n j j = ∑ s, elimInProof_44 n s j ^ 2 := by
  simp [matrixInProof_267, Matrix.sum_apply, sq]

private lemma elimLeMatrix {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) (s : ArithmeticAbelianHeightsCarrier m) (j : Fin g) :
    elimInProof_44 n s j ^ 2 ≤ ∑ i, matrixInProof_267 n i i := by
  have diag_nonneg : ∀ i, 0 ≤ matrixInProof_267 n i i := fun i => by
    rw [matrixEqElim_7]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc elimInProof_44 n s j ^ 2 ≤ ∑ t, elimInProof_44 n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => elimInProof_44 n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = matrixInProof_267 n j j := (matrixEqElim_7 n j).symm
    _ ≤ ∑ i, matrixInProof_267 n i i :=
        Finset.single_le_sum (f := fun i => matrixInProof_267 n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma maxBound_94 {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma absMulAbsPow {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ} (hM : 0 < M)
    (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) (s : ArithmeticAbelianHeightsCarrier m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |elimInProof_44 n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((elimInProof_41 s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have ha1Impl : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((elimInProof_41 s).1 j).isLt
  have hu : elimInProof_44 n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (elimInProof_44 n s j)
    linarith
  · have := le_abs_self (elimInProof_44 n s j)
    linarith

theorem maxUniv : MatrixMatrixCondition_9 g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : ArithmeticAbelianHeightsCarrier m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : matrixInProof_267 n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : elimInProof_44 n s j ^ 2 ≤ T := by
    have := elimLeMatrix n s j
    rwa [hn] at this
  have h1 := maxBound_94 hsq
  have h2 := absMulAbsPow hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end Arithmetic.AbelianHeights
