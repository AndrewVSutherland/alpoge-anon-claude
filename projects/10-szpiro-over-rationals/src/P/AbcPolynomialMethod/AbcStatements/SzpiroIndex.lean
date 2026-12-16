module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40

def corollariesInProof_35 (m : ℕ) : ℕ := 3 * m + 7

def CorollariesCondition_69 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def MaxCondition_9 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → IsScalingMinimal x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (natAbsPrimeFactors x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def WeierstrassCurveIsGloballyMinimal_6 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (corollariesInProof_3 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def WeierstrassCurveIsGloballyMinimal_16 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    (|W.Δ| : ℝ) ≤ C m * (corollariesInProof_3 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def WeierstrassCurveIsGloballyMinimal_18 (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W → corollariesInProof_3 W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def WeierstrassCurveIsGloballyMinimal_13 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    faltingsHeightInt W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (corollariesInProof_3 W) + C m

def WeierstrassCurveIsGloballyMinimal_7 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * twoCubicInProof (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def WeierstrassCurveIsGloballyMinimal_17 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (corollariesInProof_3 W : ℝ) ^ (1 / ((m : ℝ) + 1))

def NumberFieldFinrankCondition_169 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_153 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def NumberFieldFinrankCondition_87 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def NumberFieldFinrankCondition_110 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDiscLog W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_91 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDiscLog W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def NumberFieldFinrankCondition_146 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, minDiscOrd v W = 0) →
        ht (jInv W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def maxSzpiroIndex_3 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex m)) 1 ^ 3

def maxSzpiroIndex_2 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex m)) 1 ^ 7

def maxSzpiroIndex (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex m)) 1 ^ 7

def corollariesInProof_53 (K : ℕ → ℕ) (X : ℕ) : ℕ := maxSzpiroIndex K 0 * X ^ 7

def maxInProof_27 (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (corollariesInProof_35 m)) 1 + 8

def maxInProof_19 (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (corollariesInProof_35 m)) 1 ^ 2

def corollariesInProof_62 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * maxSzpiroIndex K 0

def szpiroIndexInProof (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (szpiroIndex m) + 12)

def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72

def corollariesInProof_40 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (corollariesInProof_35 m) + 12)

def corollariesInProof_37 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (corollariesInProof_35 m) + 15

def szpiroIndexInProof_2 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := szpiroIndexInProof A d 0

end Corollaries
