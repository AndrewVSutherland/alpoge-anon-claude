module
public import P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SubringCondition_2

theorem negMulLogLeLog {w m N : ℝ} (hw : 0 ≤ w) (hwmImpl : w ≤ m) (hN : 0 < N) :
    Real.negMulLog w ≤ w * (Real.log N - Real.log m) + (m / N - w) := by
  rcases hw.eq_or_lt with rfl | hw0
  · simpa using div_nonneg hwmImpl hN.le
  · have hm : 0 < m := hw0.trans_le hwmImpl
    have key := Real.log_le_sub_one_of_pos (show 0 < m / (N * w) by positivity)
    rw [Real.log_div hm.ne' (by positivity), Real.log_mul hN.ne' hw0.ne'] at key
    have e : w * (m / (N * w) - 1) = m / N - w := by field_simp
    have k2Impl := mul_le_mul_of_nonneg_left key hw0.le
    rw [Real.negMulLog]
    nlinarith

theorem negMulLogBound {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤
      Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  calc ∑ i ∈ s, Real.negMulLog (w i)
      ≤ ∑ i ∈ s, (w i * (Real.log s.card - Real.log (∑ k ∈ s, w k)) + ((∑ k ∈ s, w k) / s.card - w i)) :=
        Finset.sum_le_sum fun i hi =>
          negMulLogLeLog (hw i) (Finset.single_le_sum (fun k _ => hw k) hi) hN
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul, Real.negMulLog]
        field_simp
        ring

def relBound_6 {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

theorem relBoundEqUniv {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) :
    relBound_6 v j = (Finset.univ.filter fun i => v j i ≠ 0).card := by
  rw [relBound_6, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all

theorem valueNonneg_131 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}
    (h : IsRowAllocation v sh w) : 0 ≤ logWeightPlusEntropy v w := by
  unfold logWeightPlusEntropy
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  have hw0 := h.nonneg j i
  have hw1 : w j i ≤ 1 :=
    calc w j i ≤ ∑ k, w j k := Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)
      _ = 1 := h.row j
  refine add_nonneg ?_ (Real.negMulLog_nonneg hw0 hw1)
  by_cases hvImpl : v j i = 0
  · simp [h.supp j i hvImpl]
  · exact mul_nonneg hw0 (Real.log_nonneg (by exact_mod_cast Int.one_le_abs hvImpl))

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

section ShapeKindData
variable (h : IsRowAllocation (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem inlEqZero_3 {j j' : ρ} (hj : j ≠ j') : w j (.inl j') = 0 :=
  h.supp j (.inl j') (by simp [Matrix.one_apply_ne hj])

theorem inlIdentity_66 (j : ρ) : w j (.inl j) = u j := by
  have hc := h.col (.inl j)
  rw [Finset.sum_eq_single j (fun j' _ hj' => inlEqZero_3 h hj') (by simp)] at hc
  simpa using hc

theorem inrEqSub_2 (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  have hr := h.row j
  rw [Fintype.sum_sum_type,
    Finset.sum_eq_single j (fun j' _ hj' => inlEqZero_3 h (Ne.symm hj')) (by simp),
    inlIdentity_66 h] at hr
  linarith

theorem matrixEqInr_6 : logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [← Finset.sum_add_distrib]
  unfold logWeightPlusEntropy
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type]
  have hl : ∑ j', (w j (.inl j') * Real.log |((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j (.inl j') : ℤ) : ℝ)| +
      Real.negMulLog (w j (.inl j'))) = Real.negMulLog (u j) := by
    rw [Finset.sum_eq_single j]
    · simp [inlIdentity_66 h]
    · intro j' _ hj'
      simp [inlEqZero_3 h (Ne.symm hj')]
    · simp
  rw [hl]
  simp only [Matrix.fromCols_apply_inr, Finset.sum_add_distrib]
  ring

theorem negMulLogLeBinEntropy (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + relBound_6 v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0 with hs
  have hu0 : 0 ≤ u j := inlIdentity_66 h j ▸ h.nonneg j (.inl j)
  have hoff : ∀ i, i ∉ s → w j (.inr i) = 0 := fun i hi =>
    h.supp j (.inr i) (by simpa [hs] using hi)
  have hNormLeX : ∑ i, Real.negMulLog (w j (.inr i)) = ∑ i ∈ s, Real.negMulLog (w j (.inr i)) :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hoff i hi]).symm
  have hENNRealGt : ∑ i ∈ s, w j (.inr i) = 1 - u j := by
    rw [← inrEqSub_2 h j]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi
  have hb := negMulLogBound s (fun i => w j (.inr i)) (fun i => h.nonneg j _)
  simp only [hENNRealGt] at hb
  have hcard : s.card = relBound_6 v j := (relBoundEqUniv v j).symm
  have hAlgebraMapNeZero : 0 ≤ Real.log s.card := Real.log_natCast_nonneg _
  have hl1Impl : Real.log s.card ≤ Real.log (c + relBound_6 v j : ℕ) := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (Nat.cast_le.mpr (by rw [hcard]; exact Nat.le_add_left _ _))
  have hm : (1 - u j) * Real.log s.card ≤ Real.log s.card := by nlinarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hNormLeX]
  linarith

theorem inrLeLam {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have hcol : ∀ i, ∑ j, w j (.inr i) = sh i := fun i => by simpa using h.col (.inr i)
  calc ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)|
      ≤ ∑ j, ∑ i, w j (.inr i) * (lam i - a j) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        by_cases hvImpl : v j i = 0
        · simp [h.supp j (.inr i) (by simpa using hvImpl)]
        · exact mul_le_mul_of_nonneg_left (hl j i hvImpl) (h.nonneg j _)
    _ = ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
        simp only [← hcol, ← inrEqSub_2 h, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i j => lam i * w j (.inr i)), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem matrixLeLam {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) (c : ρ → ℕ) :
    logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w ≤ ∑ i, lam i * sh i - ∑ j, a j +
      ∑ j, (a j * u j + Real.binEntropy (u j)) + ∑ j, Real.log (c j + relBound_6 v j : ℕ) := by
  rw [matrixEqInr_6 h]
  have h1 := inrLeLam h hl
  have h2 : ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) ≤
      ∑ j, (Real.binEntropy (u j) + Real.log (c j + relBound_6 v j : ℕ)) :=
    Finset.sum_le_sum fun j _ => negMulLogLeBinEntropy h (c j) j
  have h3 : ∑ j, a j * (1 - u j) = ∑ j, a j - ∑ j, a j * u j := by
    simp [mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib] at h2 ⊢
  linarith

end ShapeKindData

end SubringCondition_2
end ArithmeticProofFramework
