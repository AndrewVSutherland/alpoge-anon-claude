module

public import P.GaussianGeometryMethod.UltralimitSequences.InfDepth

@[expose] public section

open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory

variable {n : ℕ} (o : Fin n)

theorem elimEqMul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (elimInProof_7 o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [elimInProof_7, hj]) (by simp)]
  simp [elimInProof_7]

theorem subMembershipIdentity_16 (t : ℝ≥0) (l : ℕ) : subMembership (elimInProof_7 o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [subMembership, Finset.sum_eq_single o (fun j _ hj => by simp [elimInProof_7, hj]) (by simp)]
  simp [elimInProof_7]

theorem addEqElim (i : ℕ) : infInProof o (i + 1) = infInProof o i + elimInProof_7 o 1 := by
  funext j
  simp only [infInProof, elimInProof_7, Pi.add_apply]
  split_ifs <;> simp

theorem subMembershipEqZero_3 (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : subMembership (infInProof o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [infInProof, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem elimIdentity_72 (i : ℕ) (j : Fin n) :
    (infInProof o i j : ℝ) - elimInProof_7 o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [infInProof, elimInProof_7]
  · simp only [infInProof, elimInProof_7, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem sumEqRange_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem elimLePow (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((infInProof o i j : ℝ) - elimInProof_7 o i j) * (infInProof o i j' - elimInProof_7 o i j') * (min (j : ℕ) j' + 1)
      ≤ (o : ℕ) ^ 2 * n / 2 := by
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.isLt
  calc _ ≤ ∑ j : Fin n, ∑ j' : Fin n,
        (if (j : ℕ) < o then 1 else 0) * (if (j' : ℕ) < o then (j' : ℝ) + 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [elimIdentity_72, elimIdentity_72]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, sumEqRange_2 o fun _ => 1, sumEqRange_2 o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end ArithmeticProofFramework.Ultralimits.OptionMapProdMapTheory
