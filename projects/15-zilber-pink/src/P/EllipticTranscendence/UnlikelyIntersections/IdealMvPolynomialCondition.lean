import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DimFinrankCondition_2

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def heightOneSpectrumValuation_24 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def logFinrank_12 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (heightOneSpectrumValuation_24 K x) / (Module.finrank ℚ K : ℝ)

def logFinrankFinrank (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (logFinrank_12 K x + IsogenyEstimates.logNumberField_2 K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + IsogenyEstimates.logNumberField_2 K₀)

def NumberFieldFinrankCondition_114 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ IsogenyEstimates.affineHeightImpl (x i / x j) ≤ logFinrankFinrank A B K₀ K x

def NumberFieldAffineHeightCondition_9 : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      IsogenyEstimates.affineHeightImpl (x i / x j) ≤ A * (logFinrank_12 K x + IsogenyEstimates.logNumberField_2 K + (Module.finrank ℚ K : ℝ) ^ B)

def NumberFieldFinrankCondition_288 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), IsogenyEstimates.affineHeightImpl (x i / x j) ≤ logFinrankFinrank A B K₀ K x

def IdealCondition_6 : Prop := NumberFieldFinrankCondition_288 → NumberFieldFinrankCondition_114

def IdealCondition_5 : Prop := NumberFieldAffineHeightCondition_9 → NumberFieldFinrankCondition_114

def optionEquivLeftEqZero {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def DimFinrankCondition {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def submoduleInProof_86 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q ∧ ∀ i, x i ≠ 0}

def finrankSubmodule_2 {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, optionEquivLeftEqZero a x = 1})

def polynomialMvPolynomial_2 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (finrankSubmodule_2 (submoduleInProof_86 q) : ℤ) - (UnlikelyIntersections.trdegMvPolynomial q : ℤ)

def IdealMvPolynomialCondition_81 : Prop :=
  NumberFieldFinrankCondition_114 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DimFinrankCondition p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), DimFinrankCondition q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ submoduleInProof_86 q, optionEquivLeftEqZero a x = 1) →
        UnlikelyIntersections.trdegMvPolynomial p < UnlikelyIntersections.trdegMvPolynomial q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ submoduleInProof_86 q, optionEquivLeftEqZero a x = 1

def IdealMvPolynomialCondition_25 : Prop :=
  NumberFieldFinrankCondition_114 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DimFinrankCondition p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, DimFinrankCondition q ∧ p ≤ q ∧ polynomialMvPolynomial_2 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), DimFinrankCondition q → p ≤ q → polynomialMvPolynomial_2 q < e → ∃ q' ∈ Qs, q' ≤ q

def IdealMvPolynomialCondition_18 : Prop :=
  NumberFieldFinrankCondition_114 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DimFinrankCondition p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | DimFinrankCondition q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), DimFinrankCondition q' → p ≤ q' → q' < q →
        polynomialMvPolynomial_2 q < polynomialMvPolynomial_2 q'}.Finite

theorem idealMvPolynomial_34 (n : ℕ) : DimFinrankCondition (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem singleEqPow {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    optionEquivLeftEqZero (a + b) x = optionEquivLeftEqZero a x * optionEquivLeftEqZero b x := by
  unfold optionEquivLeftEqZero
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem oneIdentity_49 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : optionEquivLeftEqZero 0 x = 1 := by
  simp [optionEquivLeftEqZero]

end

end DimFinrankCondition_2
