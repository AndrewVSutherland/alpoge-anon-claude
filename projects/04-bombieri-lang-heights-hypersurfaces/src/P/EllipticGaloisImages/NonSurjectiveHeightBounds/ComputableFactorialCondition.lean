module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

def RelativeInequalityAtCondition_2 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A d n)

def NaturalInequalityAtCondition_26 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)

def corollariesInProof_10 : ℕ := 80

def corollariesInProof_60 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def ackGt_4 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + corollariesInProof_60 A d * (g + 1)

def arithmeticGenus (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def corollariesInProof_5 (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def ackGt_12 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  arithmeticGenus d (ackGt_4 A d g)

def ackGt_33 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := corollariesInProof_5 d (ackGt_12 A d g)

def corollariesInProof_108 (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def corollariesInProof_481 (K : ℕ → ℕ) : ℕ := corollariesInProof_108 (K 82) + 1

def corollariesInProof_399 (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ corollariesInProof_60 A 1

def NumberFieldWeierstrassCurveCondition_86 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ ZModMatrixCondition W p → heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def NumberFieldWeierstrassCurveCondition_67 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ ZModMatrixCondition W p →
      ht (jInv W) ≤ 85 * heightOneSpectrumCondExp W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def weierstrassCurveJInv (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv W ∧
    (∀ v ∉ S, condExp v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ ZModMatrixCondition W p}

def DiscrNatAbsCondition (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def PolynomialNatDegreeCondition_4 {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def SmoothModelIsProperCondition (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    DiscrNatAbsCondition F S g → ∀ j ∈ weierstrassCurveJInv F S, ht j ≤ H (finrank ℚ F) g

def NumberFieldHeightOneSpectrum_42 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    DiscrNatAbsCondition F S g → ∀ j ∈ weierstrassCurveJInv F S,
      PolynomialNatDegreeCondition_4 (finrank ℚ F) (c (finrank ℚ F) g) j

def NumberFieldHeightOneSpectrum_33 (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    DiscrNatAbsCondition F S g → (weierstrassCurveJInv F S).encard ≤ m (finrank ℚ F) g

def WeierstrassCurveIsCoprimeCondition_2 (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ corollariesInProof_3 W →
    p.Prime → 13 ≤ p → ZModMatrixCondition (W.baseChange ℚ) p

def WeierstrassCurveIsCoprimeCondition (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ ZModMatrixCondition (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def CorollariesCondition_38 : Prop := NumberFieldWeierstrassCurveCondition_86 corollariesInProof_10

def AckGtCondition : Prop :=
  ∀ A : ℕ → ℕ → ℕ, RelativeInequalityAtCondition_2 A → NumberFieldWeierstrassCurveCondition_67 (corollariesInProof_60 A) ∧
    SmoothModelIsProperCondition (ackGt_4 A) ∧
    NumberFieldHeightOneSpectrum_42 (ackGt_12 A) ∧ NumberFieldHeightOneSpectrum_33 (ackGt_33 A)

def CorollariesCondition_261 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, RelativeInequalityAtCondition_2 A →
    WeierstrassCurveIsCoprimeCondition (corollariesInProof_399 A) ∧ WeierstrassCurveIsCoprimeCondition_2 (corollariesInProof_399 A + 1)

def CorollariesCondition_269 : Prop :=
  ∀ K : ℕ → ℕ, NaturalInequalityAtCondition_26 K → WeierstrassCurveIsCoprimeCondition_2 (corollariesInProof_481 K)

def ComputableFactorialCondition_2 : Prop :=
  Computable corollariesInProof_108 ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (corollariesInProof_60 A) ∧
    Computable₂ (ackGt_4 A) ∧ Computable₂ (ackGt_12 A) ∧
    Computable₂ (ackGt_33 A)

end Corollaries.WeierstrassCurveBaseChangeTheory
