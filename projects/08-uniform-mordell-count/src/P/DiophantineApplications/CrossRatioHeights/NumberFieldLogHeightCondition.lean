module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NumberFieldLogHeightCondition_12 : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), FormCondition x →
    logHeightInProof_3 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (finRotateInProof x) - heightOneSpectrumValuation_5 x) +
      10 * k ^ 2 * heightOneSpectrumValuation_5 x + C * finrank ℚ F

end Arithmetic.PreperiodicPoints
