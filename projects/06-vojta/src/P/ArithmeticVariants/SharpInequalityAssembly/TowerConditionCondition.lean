module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.Height
public import P.ArithmeticVariants.SharpInequalityAssembly.TowerCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight
public import P.EffectiveVojtaInequality.UltrafilterFrames.TowerConstants

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldCardCondition_18 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A → (MvPolynomialAevalCondition_2 g h fun i => x (.inl (𝓛.e i))) →
    ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 σ r) (A' : _), renameInProof_8.CardNatAbsCondition (G g) ∧ renameInProof_8.EtalePointTangentFrames x V A' ∧ renameInProof_8.s < 𝓛.s ∧ renameInProof_8.heightImpl ≤ 𝓛.heightImpl + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → renameInProof_8.ρ i = rename .inr f

def NumberFieldCardCondition_24 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.heightImpl

def NumberFieldMvPolynomialCondition_115 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → TangentImpl ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  FinitePlaceInfinitePlaceCondition x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def NumberFieldInfinitePlaceCondition_34 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDet_3 x v (a w) ≠ 0) →
  (∀ w, matrixDet_3 x v (b w) ≠ 0) →
    FinitePlaceInfinitePlaceCondition x' (Matrix.of v') (infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b - card σ ^ 2)

def NumberFieldMvPolynomialCondition_61 : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, Bounded g (ρ i)) → TangentImpl ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded (2 * g) (ρ' i)) ∧ TangentImpl ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def SizeDepthCondition_2 : Prop := ∀ g : ℕ, let Z := ((arithmeticInProof (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5)

def CutOutInWeightLangCondition : Prop := PrimeCharPCondition.CutOutInWeightImpl → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldCardCondition_18 a G'
def LangRelativeFormCondition : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → LangImpl.NumberFieldPolynomialCondition G → CharZeroMvPolynomialCondition_4 a G → NumberFieldCardCondition_24 a G'
def VariantsCondition : Prop := ∀ a G, MonotoneCondition a G → (NumberFieldCardCondition_3 a G fun g => 2 ^ G g) → NumberFieldCardCondition a G → NumberFieldCardCondition_18 a G →
  NumberFieldCardCondition_24 a G → NumberFieldMvPolynomialCondition_115 a G
def TowerConditionCondition : Prop := UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.FinitePlacePrimesCondition → UltrafilterLogDerivatives.mvPolynomialMatrix.AbsoluteValueMatrixCondition_2 → NumberFieldInfinitePlaceCondition_34
def TowerConditionCondition_2 : Prop := MonotoneConditionCondition → CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition → IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_9 → NumberFieldInfinitePlaceCondition_34 → NumberFieldMvPolynomialCondition_61 →
  SizeDepthCondition_2 → (∀ a, NumberFieldMvPolynomialCondition_115 a (arithmeticInProof a)^[9 ^ 9]) → TowerCondition_6
def TowerConditionCondition_5 : Prop := TowerCondition_6 → TowerCondition_8

end Arithmetic.V.GrowthSteps
