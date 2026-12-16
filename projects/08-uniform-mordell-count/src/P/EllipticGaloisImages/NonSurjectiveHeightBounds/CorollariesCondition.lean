module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.ComputableFactorialCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def corollariesInProof_133 : ℕ := 2 ^ 51

def corollariesInProof_159 : ℕ := 2 ^ 62

def CorollariesCondition_313 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def PeriodPairLatticeCondition_31 (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def CorollariesCondition_367 : Prop := CorollariesCondition_313 → PeriodPairLatticeCondition_31 corollariesInProof_133

def WeierstrassCurveToAffineCondition_9 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖icoTwoCubic W p T‖

def CorollariesCondition_309 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_26 → PeriodPairLatticeCondition_31 corollariesInProof_133 → WeierstrassCurvePeriodPairCondition_3 →
    WeierstrassCurveToAffineCondition_9 corollariesInProof_159

def NumberFieldWeierstrassCurveCondition_104 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : AlgebraMapCarrier W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (jInv W)‖ * ‖σ ρ‖

def CorollariesCondition_298 : Prop :=
  WeierstrassCurveBaseChangeCondition → ∀ C : ℕ, WeierstrassCurveToAffineCondition_9 C → NumberFieldWeierstrassCurveCondition_104 C

def NumberFieldPrimeCondition_25 (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, VAddCondition_3 p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      heightOneSpectrumValuation_3 j ≤ 2 / (p + 1) * ht j + C

def CorollariesCondition_300 : Prop := NumberFieldHeightOneSpectrum_6 → NumberFieldPrimeCondition_25 corollariesInProof_159 corollariesInProof_10

def NumberFieldPrimeCondition_28 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), vAdd v j < 0 → (p : ℤ) ∣ vAdd v j ∨
      -((p : ℤ) ^ 2 - 1) * vAdd v j ≤ 12 * vAdd v (p : F)) →
      heightOneSpectrumValuation_3 j ≤ 1 / p * ht j + C

def CorollariesCondition_467 : Prop := NumberFieldHeightOneSpectrum_6 → NumberFieldPrimeCondition_28 corollariesInProof_10

def NumberFieldWeierstrassCurveCondition_90 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : AlgebraMapCarrier W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, pointsAlgebraicClosure W σ T ∈ AddSubgroup.zmultiples T) →
      heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def NumberFieldWeierstrassCurveCondition_118 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : AlgebraMapCarrier W, p • T = 0 → pointsAlgebraicClosure W σ T = T) →
      heightOneSpectrumValuation_3 (jInv W) ≤ 1 / p * ht (jInv W) + C

def CorollariesCondition_428 : Prop :=
  NumberFieldWeierstrassCurveCondition_68 → NumberFieldAlgebraicNumbersCondition_13 → FInProof_2 → PrimeSubgroupCondition →
    ∀ C : ℕ, NumberFieldWeierstrassCurveCondition_90 C → NumberFieldWeierstrassCurveCondition_118 C → NumberFieldWeierstrassCurveCondition_86 C

def CorollariesCondition_316 : Prop :=
  NumberFieldWeierstrassCurveCondition_86 corollariesInProof_10 → NumberFieldWeierstrassCurveCondition_54 → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, NumberFieldFinrankCondition_155 d (1 / 3600) (A d 3599)) → NumberFieldWeierstrassCurveCondition_67 (corollariesInProof_60 A)

def AckGtCondition_2 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, NumberFieldWeierstrassCurveCondition_67 (corollariesInProof_60 A) → SmoothModelIsProperCondition (ackGt_4 A)

def NumberFieldFinrankCondition_250 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    PolynomialNatDegreeCondition_4 (finrank ℚ F) (arithmeticGenus (finrank ℚ F) H) x

def CorollariesCondition_383 : Prop := NumberFieldHeightOneSpectrum_6 → NumberFieldFinrankCondition_250

def CharZeroEncardCondition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | PolynomialNatDegreeCondition_4 d c x}.encard ≤ corollariesInProof_5 d c

def NumberFieldHeightOneSpectrum_90 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → IntegralAt v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → condExp v W ≤ 1

def WeierstrassCurveIsCoprimeCondition_4 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → heightOneSpectrumCondExp (W.baseChange ℚ) = 0

def CorollariesCondition_321 : Prop := NumberFieldHeightOneSpectrum_90 → WeierstrassCurveIsCoprimeCondition_4

def CorollariesCondition_318 : Prop :=
  WeierstrassCurveIsCoprimeCondition_4 → ∀ B : ℕ → ℕ, NumberFieldWeierstrassCurveCondition_67 B → WeierstrassCurveIsCoprimeCondition (3 ^ B 1)

def CorollariesCondition_382 : Prop :=
  ∀ M : ℕ, WeierstrassCurveIsCoprimeCondition M → WeierstrassCurveIsCoprimeCondition_2 (M + 1)

def CorollariesCondition_447 : Prop :=
  IsCoprimeLogCondition_4 → NumberFieldWeierstrassCurveCondition_86 corollariesInProof_10 → ∀ k : ℕ, 1 ≤ k → WeierstrassCurveIsGloballyMinimal_4 (1 / 83) k →
    WeierstrassCurveIsCoprimeCondition_2 (corollariesInProof_108 k + 1)

end Corollaries.WeierstrassCurveBaseChangeTheory
