module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2
public import P.DiophantineApplications.ConsecutiveSquareValues.IsRationalDistanceSet

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def NumberFieldFinrankCondition_69 : Prop :=
  ∀ (f : ℤ[X]) (z : ℂ), f.Monic → aeval z f = 0 → (∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ ‖z‖) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ ∧
      finrank ℚ F ≤ f.natDegree ∧ aeval α f = 0 ∧ house (α : F) = ‖z‖

def NumberFieldAdjoinCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ →
    log |(discr F : ℝ)| ≤ (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) - 1) * log (2 * max 1 (house (α : F)))

def NumberFieldLogCondition_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), log (house x) / finrank ℚ F ≤ ht x

def NumberFieldLogCondition_39 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : 𝓞 F), ht (y : F) ≤ log (max 1 (house (y : F)))

def NumberFieldHouseCondition_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℤ[X]) (x : F),
    house (aeval x p) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * house x ^ k

def MonicAevalCondition_2 : Prop :=
  ∀ (f : ℤ[X]) (R : ℝ), f.Monic → 0 ≤ R → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R) →
    ∀ k : ℕ, k ≤ f.natDegree → |(f.coeff k : ℝ)| ≤ (f.natDegree.choose k : ℝ) * R ^ (f.natDegree - k)

def NumberFieldHeightOneSpectrum_104 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (f : ℤ[X]) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)),
    aeval α f = 0 → f.eval i ≠ 0 → IsPowerful (f.eval i) → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {aeval α (derivative f)} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def NumberFieldHeightOneSpectrum_118 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (ψ : (𝓞 F)[X]) (f : ℤ[X]) (u r : ℕ) (i y : ℤ)
    (v : HeightOneSpectrum (𝓞 F)), f.map (Int.castRingHom (𝓞 F)) = (X - Polynomial.C α) ^ u * ψ → 1 ≤ u → u < r →
    f.eval i = y ^ r → f.eval i ≠ 0 → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {ψ.eval α} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def NumberFieldHeightOneSpectrum_108 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α β : 𝓞 F) (J : ℕ), β ≠ 0 → (∀ i : ℕ, i < J → α ≠ (i : 𝓞 F)) →
    (∀ i : ℕ, i < J → ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
      v.asIdeal ∣ Ideal.span {β} ∨ v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}) →
    heightOneSpectrumValuation (rangeInProof_14 J) (α : F) ≤ J * (ht (α : F) + log (2 * J)) / 2 + ht (β : F)

def MonicNatDegreeCondition_22 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ IsPowerful (f.eval (i : ℤ))) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def MonicNatDegreeCondition_23 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def MonicNatDegreeCondition_18 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ IsPowerful (f.eval (i : ℤ))) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → IsPowerful (f.eval (i : ℤ))

def MonicNatDegreeCondition_17 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
      (∀ i : ℕ, i < M → ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + Polynomial.C c) ^ r

def SeparableConditionCondition_4 : Prop :=
  SeparableCondition → NumberFieldFinrankCondition_69 → NumberFieldAdjoinCondition_3 → NumberFieldLogCondition_35 → NumberFieldLogCondition_39 → NumberFieldHouseCondition_12 → MonicAevalCondition_2 →
    NumberFieldHeightOneSpectrum_104 → NumberFieldHeightOneSpectrum_108 → MonicNatDegreeCondition_22

def SeparableConditionCondition_8 : Prop :=
  SeparableCondition → NumberFieldFinrankCondition_69 → NumberFieldAdjoinCondition_3 → NumberFieldLogCondition_35 → NumberFieldLogCondition_39 → NumberFieldHouseCondition_12 → MonicAevalCondition_2 →
    NumberFieldHeightOneSpectrum_118 → NumberFieldHeightOneSpectrum_108 → MonicNatDegreeCondition_23

def CorollariesCondition_665 : Prop := MonicNatDegreeCondition_22 → MonicAevalCondition_2 → MonicNatDegreeCondition_18 → MonicNatDegreeCondition_9

def CorollariesCondition_680 : Prop := MonicNatDegreeCondition_23 → MonicAevalCondition_2 → MonicNatDegreeCondition_17 → MonicNatDegreeCondition_7

def CorollariesCondition_511 : Prop := MonicNatDegreeCondition_9 → CorollariesCondition_39

def MvPolynomialEvalCondition_38 (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def SqrtCondition_19 (k : ℚ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def SqrtConditionCondition : Prop :=
  ∀ S : Set ℂ, CorollariesCondition_6 S → 0 ∈ S → 1 ∈ S → (∃ z ∈ S, z.im ≠ 0) →
    ∃ k : ℚ, 0 < k ∧ SqrtCondition_19 k S

def SqrtConditionCondition_6 : Prop :=
  SqrtConditionCondition →
    (∀ k : ℚ, 0 < k → ∀ S : Set ℂ, CorollariesCondition_6 S → 0 ∈ S → 1 ∈ S → SqrtCondition_19 k S → MvPolynomialEvalCondition_38 S) →
    ∀ S : Set ℂ, CorollariesCondition_6 S → MvPolynomialEvalCondition_38 S

def NumberFieldStarRingEndCondition_3 : Prop :=
  ∀ k : ℚ, 0 < k → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) ∧ (∀ x, σ x = x → ∃ q : ℚ, x = q) ∧
      ∀ a b : ℚ, ∃ x : K, τ x = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def NumberFieldIsGaloisCondition_3 : Prop :=
  ∀ (K : Type) [Field K] (p : Fin 100 → K × K), ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ 13 ∧
    ∀ j, MvPolynomial.eval ![(p j).1, (p j).2] P = 0

def NumberFieldCondition_55 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), {x : K | ht x ≤ B}.Finite

def CorollariesCondition_508 {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, ∃ t : ℚ, (z - w) * σ (z - w) = (t : K) ^ 2

def NumberFieldMvPolynomialCondition_158 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (T : Set K) (p : Fin 100 → K)
    (P : MvPolynomial (Fin 2) K) (f : ℚ[X]) (A : Finset K),
    CorollariesCondition_508 σ T → (∀ j, p j ∈ T) → Function.Injective p → P ≠ 0 → P.totalDegree ≤ 13 →
    (∀ j, MvPolynomial.eval ![p j, σ (p j)] P = 0) →
    A = Finset.univ.image p ∪ Finset.univ.image (fun j => σ (p j)) →
    f.map (algebraMap ℚ K) = ∏ a ∈ A, (X - Polynomial.C a) →
    ∃ c₀ : ℝ, ∀ z ∈ T, z ∉ A → MvPolynomial.eval ![z, σ z] P ≠ 0 →
      heightOneSpectrumValuation f z ≤ ((f.natDegree : ℝ) - 22) * ht z + c₀

def NumberFieldMvPolynomialCondition_142 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → CorollariesCondition_508 σ T →
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z ∈ T | MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite

def SeparableConditionCondition_18 : Prop := SeparableCondition_2 → NumberFieldIsGaloisCondition_3 → NumberFieldCondition_55 → NumberFieldMvPolynomialCondition_158 → NumberFieldMvPolynomialCondition_142

def NumberFieldStarRingEndCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ) (S : Set ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) → S ⊆ Set.range τ →
    (∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z : K | τ z ∈ S ∧ MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite) →
    MvPolynomialEvalCondition_38 S

def CorollariesCondition_682 : Prop :=
  CorollariesCondition_278 → SqrtConditionCondition → SqrtConditionCondition_6 → NumberFieldStarRingEndCondition_3 → NumberFieldMvPolynomialCondition_142 → NumberFieldStarRingEndCondition_7 → EuclideanSpaceDistConditionCondition_3

end Corollaries
