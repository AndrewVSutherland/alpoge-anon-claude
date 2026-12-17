import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (AbsoluteValueMatrixCondition)
open AbcStatement (ht)
open Fintype (card)

def NumberFieldMatrixCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → MatrixVecMulCondition_2 x V X

def NumberFieldRelativeInequalityAt_2 : Prop := MonotoneConditionCondition → NumberFieldAbcStatementCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → EtalePointTangentFrames 𝓛 c x V A →
    (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ J → ¬ MatrixVecMulCondition_2 x V (J / k) →
    ∃ l, J ≤ existsLogCard 0 2 g * ht (x l)

def NumberFieldInfinitePlaceCondition_7 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι)
  (κ₁ : FinitePlace F → DepTauCardDepData ι) (S : Finset (FinitePlace F)) (sh : φ → DepTauCardDepData ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S → (∀ w, sh (a w) = infinitePlaceInProof w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    infinitePlaceMult_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def NumberFieldInfinitePlaceCondition_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι)
  (κ₁ : FinitePlace F → DepTauCardDepData ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def ArithmeticFixedDegreeCondition_6 : Prop := MonotoneConditionCondition → MvPolynomialBoundedDegreeCondition → NumberFieldAbcStatementCondition →
  NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → AbsoluteValueMatrixCondition → MatrixLeadCondition → CardShiftConditionCondition → NumberFieldInfinitePlaceCondition_29 (existsLogCard 0 2)

end Arithmetic.FixedDegree
