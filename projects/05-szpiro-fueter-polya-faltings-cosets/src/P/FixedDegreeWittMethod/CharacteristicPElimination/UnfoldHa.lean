module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open MvPolynomial

namespace Arithmetic.WittVectorMethod.IntegerPointTransfer

private theorem arithmeticNonneg_7 (x : ℤ) : 0 ≤ Arithmetic.intLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem arithmeticEqZero_3 : Arithmetic.intLogHeight 0 = 0 := by
  simp [Arithmetic.intLogHeight]

private theorem arithmeticBound_21 (x y : ℤ) : Arithmetic.intLogHeight (x - y) ≤ Arithmetic.intLogHeight x + Arithmetic.intLogHeight y + Real.log 2 := by
  unfold Arithmetic.intLogHeight
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have hvImpl : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have htriImpl : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem renameIdentity_24 {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem monomialLeDegree_3 {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem unfoldHa : MvPolynomialInjectiveCondition := by
  unfold MvPolynomialInjectiveCondition
  intro ι ι' e k k' Q J F a a' he realInProof_73 hF ha ha'
  unfold Arithmetic.CharZeroCondition at hF ⊢
  obtain ⟨hdegImpl, hcoeff⟩ := hF
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJImpl : 0 ≤ J := by linarith
  have finsuppSingle_53 : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * Arithmetic.intLogHeight c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [arithmeticEqZero_3, mul_zero]
      exact hJImpl
    · have h := hcoeff d
      push_cast at h
      exact h
  have coeffInProof_54 : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (monomialLeDegree_3 b)
      _ ≤ k' := by omega
  refine ⟨⟨coeffInProof_54 a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := finsuppSingle_53 _ (renameIdentity_24 he F a m)
    have h2 := mul_nonneg hAevalGtElim (arithmeticNonneg_7 ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (coeffInProof_54 a ha) (coeffInProof_54 a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := finsuppSingle_53 _ (renameIdentity_24 he F a m)
    have h2 := finsuppSingle_53 _ (renameIdentity_24 he F a' m)
    have differentiableOnEqExp : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left differentiableOnEqExp hAevalGtElim
    have h4 := mul_le_mul_of_nonneg_left (arithmeticBound_21 ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) hAevalGtElim
    nlinarith

end Arithmetic.WittVectorMethod.IntegerPointTransfer
