import P.EffectiveHeightBounds.KappaConstants.Kappa3
section

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
theorem oneBound_230 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ univSup_6 r a := by
  unfold univSup_6
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem mulLeUniv {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (univSup_6 r a - 1) * r ≤ Finset.univ.sup a := by
  unfold univSup_6
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem univLeSum {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem powBoundInProof_780 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    univSup_8 r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold univSup_8 univSup_6
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem addBound_394 {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ univSup_6 r a * univSup_8 r a i + univSup_6 r a := by
  have hk := oneBound_230 hr a
  have h1 := Nat.div_add_mod (a i) (univSup_6 r a)
  have h2 := Nat.mod_lt (a i) (show 0 < univSup_6 r a by omega)
  unfold univSup_8
  omega

theorem oneBoundSumLeSum : UnivSupCondition_4 := by
  intro N r a hr
  have hk := oneBound_230 hr a
  have hsum : (∑ i, a i) + N ≤ univSup_6 r a * (∑ i, univSup_8 r a i) + N * univSup_6 r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => addBound_394 hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have hMulNonneg : (univSup_6 r a - 1) * r ≤ ∑ i, a i :=
    (mulLeUniv r a).trans (univLeSum a)
  refine ⟨powBoundInProof_780 hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, univSup_8 r a i
    set k := univSup_6 r a
    have hMulEqBy_25 : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast hMulNonneg
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hdivImpl : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ hCompletionIdentityEqUnfold]; exact hMulEqBy_25
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hdivImpl hN
    rw [mul_div_assoc]
    nlinarith
  · unfold univSup_6
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (univLeSum a)

end ExplicitBounds.SubspaceTheorem
