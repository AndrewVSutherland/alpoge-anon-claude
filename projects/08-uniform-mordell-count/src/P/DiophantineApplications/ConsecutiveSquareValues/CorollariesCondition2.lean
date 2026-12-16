module
public import P.DiophantineApplications.ConsecutiveSquareValues.IsRationalDistanceSet

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

section Defs

variable {F : Type} [Field F] [NumberField F]

def heightOneSpectrumValuation_17 (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F y),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightOneSpectrumValuation_18 (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def CorollariesCondition_61 (τ : F ≃ₐ[ℚ] F) (T : Set F) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, (x - y) * τ (x - y) = (q : F) ^ 2

open scoped Classical in
def univImage_4 (τ : F ≃ₐ[ℚ] F) {n : ℕ} (p : Fin n → F) : Finset F :=
  Finset.univ.image p ∪ Finset.univ.image (fun i => τ (p i))

open scoped Classical in
def univImage_20 {n : ℕ} (p : Fin n → F) : ℚ[X] :=
  ∏ m ∈ Finset.univ.image (fun i => minpoly ℚ (p i)), m

def InjectiveMvPolynomialCondition_5 (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F) :
    Prop :=
  CorollariesCondition_61 τ T ∧ Function.Injective p ∧ (∀ i, p i ∈ T) ∧
    ∀ i, MvPolynomial.eval ![p i, τ (p i)] P = 0

end Defs

def PrimeCondition_19 (D m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ¬ (p : ℤ) ∣ D → (p : ℤ) ^ 2 ∣ m

def EvalPrimeConditionCondition_2 (g : ℤ[X]) (J : ℕ) : Prop :=
  ∀ i < J, g.eval (i : ℤ) ≠ 0 ∧ PrimeCondition_19 g.discr (g.eval (i : ℤ))

def rangeInProof_14 (J : ℕ) : ℚ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℚ))

def NumberFieldCondition_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → heightOneSpectrumValuation_18 y ≤ ht y / 2

def NumberFieldCondition_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), heightOneSpectrumValuation_17 y ≤ ht y

def NumberFieldSumCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 →
    sumInProof_2 (n : F) ≤ Real.log |(n : ℝ)|

def NumberFieldLogCondition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : F), ht (x - y) ≤ ht x + ht y + Real.log 2

def NumberFieldLogCondition_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ht (n : F) ≤ Real.log (n + 1)

def NumberFieldCondition_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), 0 ≤ ht x

def NumberFieldLogCondition_33 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (φ : F →+* ℂ) (x : F), Real.log (max 1 ‖φ x‖) ≤ finrank ℚ F * ht x

def NumberFieldCondition_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (x : F), ht (τ x) = ht x

def NumberFieldMvPolynomialCondition_136 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F), ∃ C : ℝ, ∀ z w : F,
    ht (MvPolynomial.eval ![z, w] P) ≤ P.totalDegree * (ht z + ht w) + C

def NumberFieldHeightOneSpectrum_125 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)), g.Monic → aeval x g = 0 →
    g.eval i ≠ 0 → PrimeCondition_19 g.discr (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (g.discr : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def RangeSeparableCondition : Prop :=
  ∀ J : ℕ, (rangeInProof_14 J).Separable ∧ (rangeInProof_14 J).natDegree = J

def NumberFieldMonicCondition_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (J : ℕ), g.Monic → g.discr ≠ 0 → aeval x g = 0 →
    EvalPrimeConditionCondition_2 g J →
    heightOneSpectrumValuation (rangeInProof_14 J) x ≤
      Real.log |(g.discr : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def CorollariesCondition_505 : Prop :=
  NumberFieldCondition_32 → NumberFieldSumCondition_2 → NumberFieldHeightOneSpectrum_125 → NumberFieldMonicCondition_7

def NumberFieldFinrankCondition_312 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (g : ℤ[X]) (x : F), g.Monic → g.discr ≠ 0 →
    aeval x g = 0 → EvalPrimeConditionCondition_2 g J → ((J : ℝ) / 2 - 2) * ht x ≤
      Real.log |(g.discr : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def SeparableConditionCondition_15 : Prop :=
  SeparableCondition → RangeSeparableCondition → NumberFieldMonicCondition_7 → NumberFieldLogCondition_10 → NumberFieldLogCondition_22 →
    NumberFieldFinrankCondition_312

def NumberFieldIsIntegralCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ), 1 ≤ B → IsIntegral ℤ x →
    IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ →
    (∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) →
      Real.log |(NumberField.discr F : ℝ)| ≤
        finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B)

def MonicAevalCondition : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), g.Monic → 1 ≤ B →
    (∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B) →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log (2 * B)

def CharZeroIntermediateFieldCondition_9 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, ∃ B : ℝ, ∀ g : ℤ[X], g.Monic → g.natDegree ≤ r →
    g.discr ≠ 0 →
    EvalPrimeConditionCondition_2 g J → ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B

def LangConditionAvoidsCentersCondition : Prop :=
  NumberFieldFinrankCondition_312 → NumberFieldLogCondition_33 → NumberFieldCondition_20 → NumberFieldIsIntegralCondition_3 →
    MonicAevalCondition →
    CharZeroIntermediateFieldCondition_9

def MonicNatDegreeCondition_21 : Prop :=
  ∀ (r : ℕ) (B : ℝ),
    {g : ℤ[X] | g.Monic ∧ g.natDegree ≤ r ∧
      ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B}.Finite

def DiscrCondition : Prop := ∀ (g : ℤ[X]) (k : ℤ), (g.comp (X + C k)).discr = g.discr

def MonicCastRingHomCondition : Prop :=
  ∀ f : ℤ[X], f.Monic → ((f.map (Int.castRingHom ℚ)).Separable ↔ f.discr ≠ 0)

def DiscrConditionCondition_2 : Prop :=
  CharZeroIntermediateFieldCondition_9 → MonicNatDegreeCondition_21 → DiscrCondition → MonicCastRingHomCondition → MonicNatDegreeCondition_9

def CorollariesCondition_571 : Prop := MonicCastRingHomCondition → MonicNatDegreeCondition_9 → CorollariesCondition_39

def MonicNatDegreeCondition_15 : Prop :=
  ∀ f : ℤ[X], f.Monic → 1 ≤ f.natDegree →
    ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧
    g.discr ≠ 0 ∧ g ∣ f ∧ f ∣ g ^ f.natDegree

def MonicNatDegreeCondition_13 : Prop :=
  ∀ (r : ℕ) (f g : ℤ[X]) (k y : ℤ), g.Monic → 2 ≤ g.natDegree → g.discr ≠ 0 →
    f.natDegree = r → g ∣ f → f ∣ g ^ r → f.eval k = y ^ r → f.eval k ≠ 0 →
      PrimeCondition_19 g.discr (g.eval k)

def DiscrConditionCondition : Prop :=
  CharZeroIntermediateFieldCondition_9 → MonicNatDegreeCondition_21 → DiscrCondition → MonicNatDegreeCondition_15 → MonicNatDegreeCondition_13 →
    MonicNatDegreeCondition_7

def CorollariesCondition_6 (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, ‖z - w‖ = (q : ℝ)

def MvPolynomialEvalCondition_35 : Prop :=
  ∀ S : Set ℂ, CorollariesCondition_6 S → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
    ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def MvPolynomialHouseExpHouseData : Prop :=
  ∀ S : Set ℂ, CorollariesCondition_6 S →
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0) ∨
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), finrank ℚ K = 2 ∧ a ≠ 0 ∧
      (∀ x ∈ K, starRingEnd ℂ x ∈ K) ∧ (∃ x ∈ K, starRingEnd ℂ x ≠ x) ∧
      (∀ z ∈ S, a * z + b ∈ K) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        ∃ q : ℚ, a * (z - w) * starRingEnd ℂ (a * (z - w)) = (q : ℂ) ^ 2

def NumberFieldFinrankCondition_299 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl → ∀ T : Set F,
    CorollariesCondition_61 τ T → ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧
      ∀ x ∈ T, MvPolynomial.eval ![x, τ x] P = 0

def CorollariesCondition_597 : Prop := MvPolynomialHouseExpHouseData → NumberFieldFinrankCondition_299 → MvPolynomialEvalCondition_35

def CorollariesCondition_278 : Prop := MvPolynomialEvalCondition_35 → EuclideanSpaceDistConditionCondition_3

def CorollariesCondition_678 : Prop := EuclideanSpaceDistConditionCondition_3 → EuclideanSpaceDistConditionCondition_5

def CardMvPolynomialCondition_29 : Prop :=
  ∀ (F : Type) [Field F] (s : Finset (F × F)), s.card ≤ 100 → ∃ P : MvPolynomial (Fin 2) F,
    P ≠ 0 ∧ P.totalDegree ≤ 13 ∧ ∀ p ∈ s, MvPolynomial.eval ![p.1, p.2] P = 0

def NumberFieldFinrankCondition_229 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (p : Fin n → F),
    (univImage_20 p).Separable ∧ (univImage_20 p).natDegree = (univImage_4 τ p).card ∧
      ∀ z : F, aeval z (univImage_20 p) = ∏ ρ ∈ univImage_4 τ p, (z - ρ)

def NumberFieldHeightOneSpectrum_109 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (τ : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) (w : F) (q : ℚ),
    w * τ w = (q : F) ^ 2 → v.valuation F w = WithZero.exp (-1) → v.valuation F (τ w) ≠ 1

def NumberFieldMvPolynomialCondition_156 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (P : MvPolynomial (Fin 2) F) (v : HeightOneSpectrum (𝓞 F)) (a b a' b' : F),
    (∀ m, v.valuation F (P.coeff m) ≤ 1) → v.valuation F a ≤ 1 → v.valuation F b ≤ 1 →
      v.valuation F a' ≤ 1 → v.valuation F b' ≤ 1 → v.valuation F (a - a') < 1 →
        v.valuation F (b - b') < 1 → MvPolynomial.eval ![a', b'] P = 0 →
          v.valuation F (MvPolynomial.eval ![a, b] P) < 1

open scoped Classical in
def NumberFieldFinrankCondition_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), InjectiveMvPolynomialCondition_5 τ T p P →
      ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) → MvPolynomial.eval ![z, τ z] P ≠ 0 →
        heightOneSpectrumValuation (univImage_20 p) z ≤ heightOneSpectrumValuation_17 z + heightOneSpectrumValuation_17 (τ z) +
          sumInProof_2 (MvPolynomial.eval ![z, τ z] P) + ∑ i, ht (z - p i) / 2 +
            ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, ht (z - ρ) + C

def CorollariesCondition_570 : Prop :=
  NumberFieldCondition_32 → NumberFieldSumCondition → NumberFieldHeightOneSpectrum_109 → NumberFieldMvPolynomialCondition_156 →
    NumberFieldFinrankCondition_229 → NumberFieldFinrankCondition_8

def NumberFieldFinrankCondition_342 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), InjectiveMvPolynomialCondition_5 τ T p P →
      P.totalDegree ≤ 13 → ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) →
        MvPolynomial.eval ![z, τ z] P ≠ 0 → ht z ≤ C

def CorollariesCondition_632 : Prop :=
  NumberFieldFinrankCondition_194 → NumberFieldFinrankCondition_8 → NumberFieldFinrankCondition_229 → NumberFieldCondition_35 → NumberFieldSumCondition →
    NumberFieldMvPolynomialCondition_136 → NumberFieldCondition_28 → NumberFieldLogCondition_10 → NumberFieldCondition_20 → NumberFieldFinrankCondition_342

def CorollariesCondition_642 : Prop := CardMvPolynomialCondition_29 → NumberFieldFinrankCondition_342 → NumberFieldFinrankCondition_299

end Corollaries
