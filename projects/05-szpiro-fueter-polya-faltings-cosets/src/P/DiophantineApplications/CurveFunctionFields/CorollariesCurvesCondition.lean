module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.DiophantineApplications.CurveFunctionFields.PlaneModel
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition
public import P.DiophantineApplications.CurveFunctionFields.CharZeroTranscendentalCondition
public import P.DiophantineApplications.CurveFunctionFields.IsDomainDerivationCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField Arithmetic.V
open Corollaries.Curves (IsCurveFunctionField DegreeLe regularDifferentials MatrixIsSymmHermiteHermiteData RelIndexCondition CharZeroTranscendentalCondition_2 CharZeroLinearIndependentCondition CharZeroTranscendentalCondition NumberFieldIsIntegralCondition
  ArithmeticCondition_304 EtaleCoordinatesFrameCurParData)

def CorollariesCurvesCondition_30 : Prop := MatrixRatFuncCondition → ValuationSubringRangeCondition → ValuationSubringIsIntegralCondition → CharZeroTranscendentalCondition_5 → CharZeroTranscendentalCondition_6 →
  CharZeroTranscendentalCondition_8 → CharZeroTranscendentalCondition_14 → CharZeroTranscendentalCondition_10 → IdealMvPolynomialCondition_26 →
  Corollaries.Curves.CharZeroTranscendentalCondition

def CorollariesCurvesCondition_19 : Prop := CharZeroTranscendentalCondition_25 → Corollaries.Curves.NumberFieldIsIntegralCondition

def CharZeroTranscendentalCondition_24 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsCurveFunctionField k K → ∀ t s : K, Transcendental k t → s ≠ 0 → RelIndexCondition k t s → RelIndexCondition k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * Corollaries.Curves.functionFieldGenus k K

def CharZeroTranscendentalCondition_21 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], IsCurveFunctionField k K → ∀ t s : K, Transcendental k t → s ≠ 0 → RelIndexCondition k t s → RelIndexCondition k t (t * s) →
    ∀ σ : Fin (Corollaries.Curves.functionFieldGenus k K) → K, LinearIndependent k σ → (∀ a, RelIndexCondition k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def CharZeroTranscendentalCondition_9 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def CharZeroCorollariesCondition : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], IsCurveFunctionField k K → Corollaries.Curves.functionFieldGenus k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → RelIndexCondition k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], Corollaries.Curves.IsModel G t y ∧ DegreeLe G n ∧ G.IsPrimitive

def CorollariesCurvesCondition_33 : Prop := CharZeroTranscendentalCondition_24 → CharZeroTranscendentalCondition_21 → CharZeroTranscendentalCondition_9 → CharZeroCorollariesCondition →
  Corollaries.Curves.ArithmeticCondition_304

def SubmoduleCondition_84 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ regularDifferentials k K ↔ ValuationSubringCondition_12 k K w

def CharZeroCorollariesCondition_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ Corollaries.Curves.functionFieldGenus k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ RelIndexCondition k t s ∧ RelIndexCondition k t (t * s)

def SubmoduleConditionCondition_53 : Prop := CharZeroGenusCondition_2 → CharZeroTranscendentalCondition_5 → IdealMvPolynomialCondition_26 → SubmoduleCondition_84 → CharZeroCorollariesCondition_5

def PlaneModelCondition : Prop := CharZeroCorollariesCondition_5 → CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → (∃ n, EtaleCoordinatesFrameCurParData n) → PlaneModelImpl

def CorollariesCurvesCondition_18 : Prop := IsDomainTensorProductCondition → CharZeroIsDomainCondition_4 → IsDomainDerivationCondition_2 → Corollaries.Curves.CharZeroAdjoinCondition


end Arithmetic.CurveFunctionFields
