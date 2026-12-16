module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain

private theorem withZeroIff_3 {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem valuationVAdd_2 : NumberFieldHeightOneSpectrum_87 := by
  intro F _ _ v x hx
  have hvImpl : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := withZeroIff_3 hvImpl
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [vAdd]

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
