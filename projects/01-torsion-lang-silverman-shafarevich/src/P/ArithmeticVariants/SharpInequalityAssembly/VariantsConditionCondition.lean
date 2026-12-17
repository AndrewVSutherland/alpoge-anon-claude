module
public import P.ArithmeticVariants.SharpInequalityAssembly.TowerConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.PrimeCharPCondition
open MvPolynomial AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One
open Fintype (card)

def MatrixRelativeInequalityAtCondition : Prop := IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_9

def MvPolynomialBoundedDegreeCondition_10 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, Bounded g (ρ i)) → (∀ l, x l ≠ 0) → TangentImpl ρ x v →
    ∃ (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.CardNatAbsCondition g ∧ 𝓛.EtalePointTangentFrames x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.heightImpl = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def ArithmeticVariantsCondition_31 : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def PrimeSubmoduleCondition_4 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCondition a G → (NumberFieldCardCondition_3 a G fun g => 2 ^ G g) → NumberFieldCardCondition a G →
  NumberFieldCardCondition_18 a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A → ∑ i, logHeight₁ (x i) = H → FinitePlaceInfinitePlaceCondition x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.heightImpl ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 σ r) (A' : Matrix (Fin renameInProof_8.s) (σ ⊕ Fin r) ℚ),
      renameInProof_8.CardNatAbsCondition (G^[3] g) ∧ renameInProof_8.EtalePointTangentFrames x V A' ∧ renameInProof_8.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → renameInProof_8.ρ i = rename .inr f) ∧
      renameInProof_8.heightImpl ≤ 𝓛.heightImpl + G^[3] g * max (2 ^ G g * 𝓛.heightImpl) (H / ((Q : ℝ) + 1))

def VariantsConditionCondition : Prop := MvPolynomialBoundedDegreeCondition_10 → ArithmeticVariantsCondition_31 → PrimeSubmoduleCondition_4 → VariantsCondition

end Arithmetic.Variants.Toolkit.PrimeCharPCondition
