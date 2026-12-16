import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)

private theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)]

private theorem valueNonneg_11 (K : Type) [Field K] [NumberField K] : 0 ≤ cfInProof K := by
  unfold cfInProof
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem valueNonneg_47 (K : Type) [Field K] [NumberField K] : 0 ≤ cfInProof_2 K := by
  unfold cfInProof_2
  linarith [Real.log_natCast_nonneg (finrank ℚ K), valueNonneg_11 K]

private theorem nLePow_15 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem kLeFactorial (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem mulNonnegCastNonneg : NumberFieldFactorialCondition := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK hTSubsetIcc hKW hT hTotalDegreeLeG hJImpl
  refine ⟨(kLeFactorial k K s y).trans (hT.trans (hTSubsetIcc.trans hTotalDegreeLeG)),
    hK.trans ((nLePow_15 K).trans (hKW.trans hTotalDegreeLeG)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (heightNonneg c) (valueNonneg_47 F))).trans hJImpl

end Arithmetic.FixedDegree
