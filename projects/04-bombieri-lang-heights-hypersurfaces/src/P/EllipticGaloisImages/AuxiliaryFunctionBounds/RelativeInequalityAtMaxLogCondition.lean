module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module

noncomputable def maxLog_2 (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈corollariesInProof_12 d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def RelativeInequalityAtMaxLogCondition : Prop :=
  NumberFieldWeierstrassCurveCondition_11 → NumberFieldWeierstrassCurveCondition_13 → ∀ A : ℕ → ℕ,
    (∀ d, RelativeInequalityAt d (1 / 100) (A d)) →
    NumberFieldWeierstrassCurveCondition_4 (maxLog_2 A) ∧ WeierstrassCurvePrimeCondition_3 (maxLog_2 A 1 1)

theorem logDiscr_13 {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : RelativeInequalityAt (finrank ℚ F) ε A) :
    LogarithmicRadicalCondition F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem keyNumberField_3 : RelativeInequalityAtMaxLogCondition := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      PeriodPairLatticeCondition_2 W → p.Prime → maxLog_2 A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → ZModMatrixCondition_2 W p := by
    intro F _ _ W p hΔ hValueNonneg_31 hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have memComplSingletonIff : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp memComplSingletonIff hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (logDiscr_13 (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (hValueNonneg_31 σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ hValueNonneg_31 hp hB hD => key F W p hΔ hValueNonneg_31 hp hB hD, ?_⟩
  intro W p hΔ hValueNonneg_31 hp hB
  refine key ℚ W p hΔ hValueNonneg_31 hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end Corollaries
