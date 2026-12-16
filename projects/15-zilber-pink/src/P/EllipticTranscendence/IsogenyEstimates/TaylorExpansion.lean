import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev numberFieldHeightOneSpectrum (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def coreInProof_22 (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def TaylorExpansionImpl (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    numberFieldHeightOneSpectrum w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      numberFieldHeightOneSpectrum w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        numberFieldHeightOneSpectrum w (q 0 - y 0) ^ T

def IntermediateFieldSubmoduleMatrixData (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → CharpolyCarrier ℚ) G)) = 0

def coreInProof_2 (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), ValuationCondition y → ValuationCondition q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      affineHeightImpl (y 0) ≤ (coreInProof_2 K : ℝ) ∨ IntermediateFieldSubmoduleMatrixData y (coreInProof_2 K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ coreInProof_2 K, TaylorExpansionImpl w y q T) →
          ∑ w ∈ S, Real.log (numberFieldHeightOneSpectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (coreInProof_22 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (coreInProof_2 K : ℝ)

end

end IsogenyEstimates.Core
