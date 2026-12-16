module
public import P.DiophantineApplications.CrossRatioHeights.Range

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def MvPolynomialIsHomogeneousCondition_76 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (arithmeticInProof_92 t) ≤ heightOneSpectrumValuation_5 (arithmeticInProof_84 t) +
          1 / ((n : ℝ) + 1) * logHeightInProof_3 (arithmeticInProof_84 t) + log |(discr F : ℝ)| + (C d n : ℝ)

def ExplicitInequalitiesCondition_5 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, ExplicitInequalitiesImpl.MvPolynomialNumberFieldCondition_6 E C → MvPolynomialIsHomogeneousCondition_76 (fun d n => 4 * E 5 d n) (C 5)

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl
