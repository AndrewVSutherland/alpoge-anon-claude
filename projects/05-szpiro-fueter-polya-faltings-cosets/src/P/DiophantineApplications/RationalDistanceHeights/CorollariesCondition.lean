module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition4

@[expose] public section

noncomputable section

namespace Corollaries.HeightOneSpectrumIsDedekindDomainTheory

open NumberField IsDedekindDomain Module Polynomial AbcStatement

def evalInProof_4 {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def SeparableConditionCondition_12 : Prop := SeparableCondition_2 → CastRingHomSeparableCondition_2 → EuclideanSpaceDistConditionCondition_7

open scoped Classical in
def NumberFieldHeightOneSpectrum_78 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ univImage_4 τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ univImage_4 τ p, ∀ ρ' ∈ univImage_4 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, evalInProof_4 A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ univImage_4 τ p → evalInProof_4 A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ univImage_4 τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (withZeroLog v (z - p i) : ℝ)) + withZeroLog v (evalInProof_4 A B z (τ z))) / 2 +
      ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def NumberFieldFinrankCondition_315 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, evalInProof_4 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ univImage_4 τ p →
          evalInProof_4 A B z (τ z) ≠ 0 →
          heightOneSpectrumValuation (univImage_20 p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (evalInProof_4 A B z (τ z))) / 2 +
              ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, ht (z - ρ) + C

def CorollariesCondition_669 : Prop :=
  NumberFieldHeightOneSpectrum_78 → NumberFieldValuationLogCondition → NumberFieldSumCondition → NumberFieldCondition_35 → NumberFieldFinrankCondition_229 →
    NumberFieldFinrankCondition_315

def NumberFieldNatDegreeCondition_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (evalInProof_4 A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def NumberFieldFinrankCondition_295 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, CorollariesCondition_61 τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, evalInProof_4 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ univImage_4 τ p → evalInProof_4 A B z (τ z) ≠ 0 → ht z ≤ C

def CorollariesCondition_583 : Prop :=
  NumberFieldFinrankCondition_194 → NumberFieldFinrankCondition_315 → NumberFieldNatDegreeCondition_11 → NumberFieldFinrankCondition_229 → NumberFieldCondition_28 →
    NumberFieldLogCondition_10 → NumberFieldCondition_20 → NumberFieldFinrankCondition_295

def PtsNatDegreeCondition : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (pts : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, evalInProof_4 A B (pts i).1 (pts i).2 = 0

def NumberFieldFinrankCondition_362 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, CorollariesCondition_61 τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | evalInProof_4 A B z (τ z) = 0}.Infinite

def CorollariesCondition_588 : Prop :=
  PtsNatDegreeCondition → NumberFieldFinrankCondition_295 → NumberFieldFinrankCondition_362

def IsCoprimeMaxCondition : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def NumberFieldIsCoprimeCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def CorollariesCondition_560 : Prop := IsCoprimeMaxCondition → NumberFieldIsCoprimeCondition

def NumberFieldIsCoprimeCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | evalInProof_4 A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def CorollariesCondition_686 : Prop := NumberFieldIsCoprimeCondition → NumberFieldCondition_28 → NumberFieldIsCoprimeCondition_2

def StarRingEndInfiniteCondition : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ corollariesInProof_33 a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def InfiniteMetricCondition : Prop :=
  ∀ S : Set ℂ, CorollariesCondition_6 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ corollariesInProof_33 a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def CorollariesCondition_688 : Prop :=
  MvPolynomialHouseExpHouseData → NumberFieldFinrankCondition_362 → NumberFieldIsCoprimeCondition_2 → StarRingEndInfiniteCondition →
    InfiniteMetricCondition

def CorollariesCondition_626 : Prop := InfiniteMetricCondition → EuclideanSpaceDistConditionCondition_6

end Corollaries.HeightOneSpectrumIsDedekindDomainTheory
