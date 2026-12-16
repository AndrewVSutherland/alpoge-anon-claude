module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open NumberField Module Polynomial IntermediateField Arithmetic.V AbcStatement Corollaries.Curves

def CharZeroMonicCondition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  IsModel G t y → ∀ (Γ : Finset K) (finiteSet_4 : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), finiteSet_4 ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : PointImpl k F), TendstoHeightPushCondition z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (supportMonomial_8 z₀ B).eval t' ≠ 0 → ∃ z : PointImpl K F, TendstoHeightPushCondition z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def ArithmeticCondition_424 : Prop := CharZeroMonicCondition_4 → MatrixTranslateIsSymmPhaseCases

def CharZeroPointCondition_9 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : MatrixIsSymmHermiteHermiteData k K), IsModel G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : PointImpl k F), TendstoHeightPushCondition z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), IsModel (spec z G) t' y' → ∀ w : PointImpl K K', TendstoHeightPushCondition w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (tableInProof_18 : MatrixIsSymmHermiteHermiteData F K') (e : 𝓑.CardCarrier ≃ tableInProof_18.CardCarrier), tableInProof_18.t = t' ∧ ∀ a, w.val (𝓑.s a) = tableInProof_18.s (e a)

def CharZeroSmoothCondition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : MatrixIsSymmHermiteHermiteData k K), IsCurveFunctionField k K → IsModel G t y → 𝓑.t = t → 𝓑.SmoothImpl → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : PointImpl k F), TendstoHeightPushCondition z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), IsModel (spec z G) t' y' → ∃ w : PointImpl K K', TendstoHeightPushCondition w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, RelIndexCondition F t' (w.val (𝓑.s a))

def ArithmeticCondition_373 : Prop := UniformlyEncardCondition → MatrixTranslateIsSymmPhaseCases → CharZeroSmoothCondition_4

def ArithmeticConditionCondition_104 : Prop := CharZeroPointCondition_9 → ArithmeticCondition_373 → DualConditionErrCondition_2

end Arithmetic.CurveFunctionFields
