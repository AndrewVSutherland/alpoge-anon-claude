import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard

def maxCandidateOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
def cardMaxCandidateOrder (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def arithmeticAbelianHeights_8 (s m κ d q t : ℕ) : ℕ := cardInProof d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ

def betaInProof (q r : ℕ) (h o A J : ℝ) (w : IhCases r → ℝ) (x : IhCases r) : ℝ :=
  if x = IhCases.polynomialMvPolynomial_4 ∨ x = IhCases.valuationEqSubring then (h + o) / J
  else if x = IhCases.beta then (q * h - A + o) / (r * J)
  else if x = IhCases.sMemEval then (A + o) / J else w x

def arithmeticInProof_25 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * submoduleMaxBeta_2 q m + 9 * d * q) * h

def MaxCandidateOrderInlCondition : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
        (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) 0 ∧
    inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
        (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) 0 +
        1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
      submoduleInProof_77 s (cardMaxCandidateOrder s q t) m *
        (d * (submoduleMaxBeta_2 q m * (h - o) + (1 - 2 / (maxCandidateOrder q t : ℝ)) * A - N - o) / arithmeticInProof_25 d q m h)

def MaxCandidateOrderInlCondition_2 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
          (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) j ∧
      inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
          (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) j +
          1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
        submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j * (d * (h - o) / arithmeticInProof_25 d q m h)

def CardMaxCandidateOrderCondition : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j ≤ arithmeticAbelianHeights_8 s m κ d q t) ∧
    Fintype.card (IhCases (maxCandidateOrder q t)) ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ 5 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ d + 1 ≤
        arithmeticAbelianHeights_8 s m κ d q t ∧
    m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ q + (maxCandidateOrder q t) ^ 4 + submoduleMaxBeta_2 q m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
    2 ≤ maxCandidateOrder q t ∧ 5 * s + 2 ≤ cardMaxCandidateOrder s q t ∧
    10 * d * (2 * submoduleMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t

end Arithmetic.BinaryForms
