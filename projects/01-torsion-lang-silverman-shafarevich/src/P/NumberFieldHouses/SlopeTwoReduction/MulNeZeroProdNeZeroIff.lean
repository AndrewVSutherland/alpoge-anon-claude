import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition2

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open NumberField

private theorem arithmeticBound (a b : ℤ) : Arithmetic.intLogHeight (a * b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem normFinrankBound_2 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    normFinrank (x * y) ≤ normFinrank x + normFinrank y := by
  unfold normFinrank
  rw [map_mul, ← add_div]
  gcongr
  exact arithmeticBound _ _

private theorem normFinrankBound_4 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : normFinrank (∏ i ∈ t, f i) ≤ ∑ i ∈ t, normFinrank (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [normFinrank, Arithmetic.intLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (normFinrankBound_2 _ _).trans (add_le_add le_rfl ih)

private theorem powIdentity_391 (k : ℕ) : (arithmeticAllDegreesForm_12 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [arithmeticAllDegreesForm_12]

theorem mulNeZeroProdNeZeroIff_2 : NumberFieldLogCondition_11 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hJImpl hL hXMemBound hM hMJ hm
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkInProof : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hCardLeG_3⟩ := hXMemBound j hj
    obtain ⟨-, hbal_2, differentiableOnEqExp, -⟩ := hm ⟨j, hj⟩
    have hptImpl : elimInProof_25 z U V (inrInl_11 u s j) = U ⟨j, hj⟩ := by simp [inrInl_11, hj, elimInProof_25]
    rw [hptImpl]
    refine ⟨?_, hbal_2, div_nonneg hγ zero_le_two, ?_⟩
    · unfold arithmeticAllDegreesForm_12
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (normFinrank (U ⟨j, hj⟩) / J) := by
        refine hCardLeG_3.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (normFinrank (U ⟨j, hj⟩) / (2 * J)) = g j * (normFinrank (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [powIdentity_391, h3]
      linarith
  · have hsum : ∑ j, normFinrank (m j) ≤ J := by
      calc ∑ j, normFinrank (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExp_3 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExp_3 F ^ 2) := by simp
        _ ≤ J := by
          by_cases hL0Impl : 0 ≤ Real.log (9 * finrankExp_3 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hL0Impl).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc normFinrank (M * ∏ j, m j) ≤ normFinrank M + ∑ j, normFinrank (m j) :=
          (normFinrankBound_2 _ _).trans (add_le_add le_rfl (normFinrankBound_4 _ _))
      _ ≤ k * J + J := add_le_add hMJ hsum
      _ ≤ (arithmeticAllDegreesForm_12 k : ℝ) * (2 * J) := by
        rw [powIdentity_391]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1Impl) hJImpl.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hk1Impl) (sub_nonneg.2 hk1Impl)) hJImpl.le]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
