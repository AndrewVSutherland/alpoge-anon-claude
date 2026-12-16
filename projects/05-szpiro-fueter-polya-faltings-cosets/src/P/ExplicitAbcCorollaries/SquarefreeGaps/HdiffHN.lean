module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NcardConditionFactorialCondition
public import P.ExplicitAbcCorollaries.SquarefreeGaps.PrimeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace NcardConditionFactorialCondition

theorem squarefreeNcard (hper : NcardCondition_2) (factorialCondition_15 : FactorialCondition_7)
    (hdiff : SquarefreeNcardCondition_2) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (hNatDegreeBound : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ PrimeConditionCondition_10 z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have hq0Impl : 0 < z.factorial ^ 2 := by positivity
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) hNatDegreeBound
    exact_mod_cast this
  have hFactorialIdentity_7 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNatDegreeBound
  have hLogLeR_2 : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := SquarefreeConditionCondition_4.sumEqNcard (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [hLogLeR_2]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have hsdImpl := hdiff z g N (by omega) hg
  have hpc := hper (PrimeConditionCondition_10 z g) _ hq0Impl (fun m => factorialCondition_15 z g m) N
  have hMulLeM : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq0Impl
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ PrimeConditionCondition_10 z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ PrimeConditionCondition_10 z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have hMulEqValuation : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have coeffInProof_52 : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  exact coeffInProof_52

end NcardConditionFactorialCondition

open NcardConditionFactorialCondition in
theorem hdiffHN : NcardConditionFactorialCondition := by
  intro hper factorialCondition_15 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, factorialInProof_82 g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold factorialInProof_82 at h; omega
  have hq : ∀ {N}, factorialInProof_82 g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold factorialInProof_82 at h; omega
  have h1 := squarefreeNcard hper factorialCondition_15 hdiff hg rfl (hM hN) (hq hN)
  have h2 := squarefreeNcard hper factorialCondition_15 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
