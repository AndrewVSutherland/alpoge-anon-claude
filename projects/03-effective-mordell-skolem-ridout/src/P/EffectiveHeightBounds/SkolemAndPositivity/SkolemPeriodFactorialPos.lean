module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic
public import P.EffectiveHeightBounds.SkolemAndPositivity.TorsionOrderTorsionOrderPos

@[expose] public section

namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

private theorem torsionBoundBound {a b : ℕ} (h : a ≤ b) : torsionBound a ≤ torsionBound b := by
  unfold torsionBound
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem rangeBound_83 (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem skolemPeriodFactorialPos : ComputableConditionCondition_8 := by
  intro A C hInt hH hRootInProof_3 hA hC K _ _ N M n α P hd hn hinj hNeInProof hα hgen hdegImpl hcoImpl r m hr hm hz m'
  have hL : 0 < skolemPeriod N := Nat.factorial_pos _
  obtain ⟨Lt, hHkill_2, hBlockTriangularEqBy, hkill⟩ := torsionOrderTorsionOrderPos K
  have hdivImpl : Lt ∣ skolemPeriod N := Nat.dvd_factorial hHkill_2 (hBlockTriangularEqBy.trans (torsionBoundBound hd))
  have hSkolemPeriodIdentity : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ skolemPeriod N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := hdivImpl
    rw [hq, pow_mul, hkill ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, hAevalGtElim, hNatDegreeLeN_2, hLogEqBy_3, hQb, heq⟩ :=
    hRootInProof_3 K N M (skolemPeriod N) (factorialInProof_57 N M) n α P hn hinj hNeInProof hα hdegImpl hcoImpl hL hSkolemPeriodIdentity r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [expPolySum]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ skolemPeriodFactorial N M := by
    unfold skolemPeriodFactorial arithmeticRoth_31 factorialInProof_57
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have hToNNRealEqBy_2 : (1 : ℝ) ≤ skolemPeriodFactorial N M := by exact_mod_cast hR1
  have hMultiplicityEqBy : (rangeFactorialSkolemPeriod A C N M : ℝ) < m := by exact_mod_cast hm
  unfold rangeFactorialSkolemPeriod at hMultiplicityEqBy
  push_cast at hMultiplicityEqBy
  by_cases hallImpl : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (skolemPeriodFactorial N M) (Q ⟨0, hpos⟩) (hAevalGtElim _) hToNNRealEqBy_2 (hQb _) m (hallImpl _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (rangeFactorial_12 A N : ℝ) * (1 + skolemPeriod N * (M + 1) + N * skolemPeriodFactorial N M +
      rangeFactorial_13 C N * (M + 2)) := by positivity
    linarith
  · push Not at hallImpl
    have hb := hA n' N _ K rfl β Q hβ (fun i => (hNatDegreeLeN_2 i).le) m
      (by simpa [expPolySum] using hz) hallImpl
    have differentiableOnEqExp : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : formHeight β ≤ skolemPeriod N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) hLogEqBy_3).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (differentiableOnEqExp _ (by positivity)) (by positivity)
    have h2 : ∑ i, formHeight (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (skolemPeriodFactorial N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (skolemPeriodFactorial N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ hToNNRealEqBy_2 fun j => hQb i j).trans (differentiableOnEqExp _ (by linarith))
        _ = n' * (skolemPeriodFactorial N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ rangeFactorial_13 C N * (M + 2 : ℝ) := by
      have hα' : formHeight α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (differentiableOnEqExp _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ rangeFactorial_13 C N := by
        exact_mod_cast rangeBound_83 C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ rangeFactorial_12 A N := by
      exact_mod_cast rangeBound_83 (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + formHeightCoeff N β Q + Real.log |(discr K : ℝ)|) ≤
        (rangeFactorial_12 A N : ℝ) * (1 + skolemPeriod N * (M + 1) + N * skolemPeriodFactorial N M +
      rangeFactorial_13 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold formHeightCoeff; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end Arithmetic.Roth.Subspace
