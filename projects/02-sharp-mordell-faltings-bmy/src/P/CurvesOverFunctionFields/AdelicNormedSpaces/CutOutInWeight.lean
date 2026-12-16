import P.CurvesOverFunctionFields.PlacesAndReductionData.PairFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def BirationalImpl : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (E : EqnLocallyOpensToBaseData k F)
  (U : Submodule k F), U ≤ pImpl k E → E.asIdealEqP + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def ModelDominatesCondition : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), MeasureProdCondition X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def MatrixTranslateIsSymmPhaseCases : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), MeasureProdCondition X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ pImpl k E → LeadInlCarrier (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : EqnLocallyOpensToBaseData k F, finrank k U₁ + 1 = finrank k U ∧ E₁.asIdealEqP + 1 = E.asIdealEqP ∧
      U₁.map (.fst k F F') ≤ pImpl k E₁ ∧ LeadInlCarrier (U₁.map (.snd k F F')) E'

def FrameSubmoduleCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * genusImpl k F ≤ finrank k U + c + 3 → c + 4 ≤ genusImpl k F →
    ∃ E, LeadInlCarrier U E ∧ 4 * (genusImpl k F : ℤ) - 4 - c ≤ E.asIdealEqP ∧ E.asIdealEqP ≤ 4 * (genusImpl k F : ℤ) - 4

def ModelValuationSubringFieldAdjoinData : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (U : Submodule k F)
  (E E₀ : EqnLocallyOpensToBaseData k F), LeadInlCarrier U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (PlaceImpl k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.asIdealEqP ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.valuationIdentity s = 1 ∧ P.valuationIdentity s' = 0

def FrameSubmoduleCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (PlaceImpl k F)), U ≤ X.R 2 0 → 3 * genusImpl k F ≤ finrank k U + c + 3 →
  100 ≤ genusImpl k F → Γ.card ≤ 4 * genusImpl k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.oneLeFinrank 0 w) ∧
      ((∀ P ∈ Γ, P.oneLeFinrank 1 w) → w = 0)

def TowerConstantsImpl : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (s s' : F)
  (Γ : Finset (PlaceImpl k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.valuationIdentity s = 1 ∧ P.valuationIdentity s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.oneLeFinrank 0 w) ∧ ((∀ P ∈ Γ, P.oneLeFinrank 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def FrameSubmoduleCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : EqnLocallyOpensToBaseData k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * genusImpl k F ≤ finrank k U + c + 3 →
  100 ≤ genusImpl k F → LeadInlCarrier U₁ E → 2 ≤ finrank k U₁ → 4 * (genusImpl k F : ℤ) - 4 - c ≤ E.asIdealEqP →
  E.asIdealEqP ≤ 4 * (genusImpl k F : ℤ) - 4 →
    96 * (4 * (genusImpl k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def FrameSubmoduleCondition_5 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), MeasureProdCondition X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def CharZeroInjectiveCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : IrreducibleSubmoduleCondition k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ genusImpl k F' = genusImpl k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def ProjectiveVarietiesCondition_2 : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), PeriodPairMatrixPrimData b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * expLen b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → UnivSupCondition b (expLen b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, expLen b A₁ v ≤ expLen b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', expLen b A'' (f v v') ≤ expLen b A v * expLen b A' v'

def FinrankCondition_5 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ N : GenElimCondition L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → SubmoduleColIdentityCondition (arithmeticPair N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.overEqLift = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.overEqLift + 2 ≤ finrank L⟮t⟯ N.1 * eNNRealLeBall (arithmeticPair N σ))

def CutOutInWeightImpl : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V), SubmoduleSpanCondition_2 ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, integralIdentity_2 ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - integralIdentity_2 ν W ∧ FinrankIntegralIdentityCondition ν U (a + ε)) ∧
  (∀ ν' a, SubmoduleSpanCondition_2 ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → FinrankIntegralIdentityCondition ν W a → FinrankIntegralIdentityCondition ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → arithmeticInProof_9 ν v ≤ a) → integralIdentity_2 ν W ≤ finrank Ω W * a) ∧ integralIdentity_2 ν (⊥ : Submodule Ω V) = 0

def ClosedConditionDimCondition_2 : Prop := ArithmeticPairCondition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ SubmoduleSpanCondition_2 ν' (.span Ω (Set.range (j ∘ e))) ∧
  integralIdentity_2 ν' (.span Ω (Set.range (j ∘ e))) = integralIdentity_2 ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → arithmeticInProof_9 ν' (j v) = arithmeticInProof_9 ν v) ∧
  ∀ N' : GenElimCondition L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → AlgOfSizeQuotOfSizeCondition N' ν e ∧ AlgOfSizeQuotOfSizeCondition N' ν' (j ∘ e)

def SubmoduleSpanCondition_56 : Prop := ArithmeticPairCondition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (tagIdentity_2 N σ j ν ν' e b) = both Ω j e ∧ PeriodPairMatrixPrimData b.1 (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) = r * arithmeticPair N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ expLenTagIdentity N σ j ν ν' e b p ∧
    Real.exp (-arithmeticPair N σ b) * expLenTagIdentity N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def BothIntegralIdentityCondition : Prop := ArithmeticPairCondition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  SubmoduleSpanCondition_2 (expLenTagIdentity N σ j ν ν' e) (both Ω j e) ∧
  integralIdentity_2 (expLenTagIdentity N σ j ν ν' e) (both Ω j e) = 2 * integralIdentity_2 ν (.span Ω (Set.range e)) - r * eNNRealLeBall (arithmeticPair N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → arithmeticInProof_9 ν v ≤ a) →
    integralIdentity_2 (expLenTagIdentity N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * eNNRealLeBall (arithmeticPair N σ) ≤ finrank Ω J * a

def NormedAddCommGroupInnerProduct : Prop := ArithmeticPairCondition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * integralIdentity_2 ν (.span Ω (Set.range e)) ≤ integralIdentity_2 (expLenTagIdentity N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), integralIdentity_2 (expLenTagIdentity N σ j ν ν' e) W' ≤ 0

def Dual : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationCardGenusDeltaData C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ flipCondition C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ flipCondition C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, flipCondition C.X (a i) (∑ l, c l • e l) = c i

def GenusConditionAlgebraMapCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → FieldPointAbsoluteValueStrictData L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → ValuationFilterCondition_2 C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ totalDegreeEqAeval C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → FinrankIntegralIdentityCondition (expLenTagIdentity C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      FinrankIntegralIdentityCondition (expLenTagIdentity C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def BirationalLiftConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → BirationalImpl
def BirationalLiftConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → BirationalImpl → ModelDominatesCondition
def LiftCondition : Prop := CardInjectiveSupportMonomialPrimes → ModelDominatesCondition → MatrixTranslateIsSymmPhaseCases
def TowerConstantsCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → FrameSubmoduleCondition_4
def TowerConstantsCondition : Prop := CardInjectiveSupportMonomialPrimes → ModelValuationSubringFieldAdjoinData
def TowerConstantsFinrankCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → FrameSubmoduleCondition
def TowerConstantsFinrankCondition : Prop := CardInjectiveSupportMonomialPrimes → TowerConstantsImpl
def TowerConstantsFinrankCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → ModelValuationSubringFieldAdjoinData → FrameSubmoduleCondition → TowerConstantsImpl → FrameSubmoduleCondition_3
def FinrankConditionCutOutInWeight_8 : Prop := CardInjectiveSupportMonomialPrimes → MatrixTranslateIsSymmPhaseCases → FrameSubmoduleCondition_4 → FrameSubmoduleCondition_3 → FrameSubmoduleCondition_5
def FinrankConditionCutOutInWeight_2 : Prop := CardInjectiveSupportMonomialPrimes → CharZeroInjectiveCondition
def FinrankConditionCutOutInWeight : Prop := ProjectiveVarietiesCondition_2
def FinrankConditionCutOutInWeight_3 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → FinrankCondition_5
def CutOutInWeightFinrankCondition : Prop := NormValuationMeanVData → CutOutInWeightImpl
def FinrankConditionCutOutInWeight_4 : Prop := NormValuationMeanVData → ClosedConditionDimCondition_2
def FinrankConditionCutOutInWeight_7 : Prop := NormValuationMeanVData → ProjectiveVarietiesCondition_2 → ClosedConditionDimCondition_2 → SubmoduleSpanCondition_56
def FinrankConditionCutOutInWeight_6 : Prop := NormValuationMeanVData → FinrankCondition_5 → CutOutInWeightImpl → ClosedConditionDimCondition_2 → SubmoduleSpanCondition_56 → BothIntegralIdentityCondition
def FinrankConditionCutOutInWeight_5 : Prop := NormValuationMeanVData → ProjectiveVarietiesCondition_2 → FinrankCondition_5 → CutOutInWeightImpl → ClosedConditionDimCondition_2 → SubmoduleSpanCondition_56 → BothIntegralIdentityCondition → NormedAddCommGroupInnerProduct
def DualCutOutInWeightCondition : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → Dual
def CutOutInWeightPositivityCondition : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → ProjectiveVarietiesCondition_2 → CutOutInWeightImpl → ClosedConditionDimCondition_2 → SubmoduleSpanCondition_56 → BothIntegralIdentityCondition → GenusConditionAlgebraMapCondition
def PositivityCountCondition : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → GenusConditionSubmoduleCondition → PositivityImpl → CountImpl → FrameSubmoduleCondition_5 → CharZeroInjectiveCondition → FinrankCondition_5 → CutOutInWeightImpl →
  ClosedConditionDimCondition_2 → BothIntegralIdentityCondition → NormedAddCommGroupInnerProduct → Dual → GenusConditionAlgebraMapCondition → Core

end Arithmetic.FunctionFieldCurves.Pair
