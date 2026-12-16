module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationInProof_2)

def DenMvPolynomialCondition_10 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, varLocalHeight (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : ArithmeticCarrier_2 α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * derivationInProof_2 c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, varLocalHeight (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, varLocalHeight (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * logDiscr F) ∧
    d * varLocalHeight (x (.inr (.inl 1))) ≤ intLogHeight (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * logDiscr F ∧
    varLocalHeight (x (.inr (.inl 1)) * derivationInProof_2 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, varLocalHeight ((mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def ArithmeticVariantsCondition_78 : Prop :=
  NumberFieldMaxCondition → NumberFieldFinrankCondition_202 → MvPolynomialTotalDegreeCondition_37 → NumberFieldExpCondition_5 → MvPolynomialEvalCondition_22 → DenMvPolynomialCondition_10

def BirationalDataCondition_5 : Prop := NumberFieldMaxCondition → NumberFieldFinrankCondition_129 → DenMvPolynomialCondition_9 → MvPolynomialTotalDegreeCondition_37 →
  DenMvPolynomialCondition_10 → MonInjectiveCondition → PrimeDenCondition_3 → NumberFieldPrimeCondition_16 → MvPolynomialEvalCondition_22 → BirationalData

theorem bGtWide_2 (form : MonInjectiveCondition) (coeff : NumberFieldPrimeCondition_16) (monInProof_6 : DenMvPolynomialCondition_3)
    (cardBound_30 : ArithmeticVariantsCondition_41) (monInProof_3 : MvPolynomialEvalCondition_22) (aevalIdentityInl : PrimeDenCondition_3)
    (updateZMod : ArithmeticVariantsCondition_50) (point : ArithmeticVariantsCondition_78) (parts : BirationalDataCondition_5) : BirationalDataCondition_3 :=
  fun bGt wide algebra short bound finrankCastPos =>
    parts bGt wide (updateZMod algebra coeff monInProof_6 monInProof_3) bound
      (point bGt short bound (cardBound_30 bGt finrankCastPos) monInProof_3) form aevalIdentityInl coeff monInProof_3

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
