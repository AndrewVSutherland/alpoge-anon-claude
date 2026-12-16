import P.CurvesOverFunctionFields.PlacesAndReductionData.Indep

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal

def FilterCondition_2 : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def FullImpl : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → SourceContDiffAtCondition F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def IterateClass : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), SourceContDiffAtCondition F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def IsClosedIsOpenCondition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  snocLast F x → ∃ X : Finset M, AtTopDimCondition F X ∧ MvPolynomialIsHomogeneousCondition_26 F m X

def FactorialCondition_23 : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def FactorialCondition_18 : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def ConsCondition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  SubmoduleBddAboveCondition F I → ∀ A B, AtTopDimCondition F A → AtTopDimCondition F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    SrcCompatAevalIffTgtData F (ValuationMvPolynomialCondition F ((n + c) • (isAlgClosedIsLocalRing id A - isAlgClosedIsLocalRing id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def CardSubmoduleCondition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  SubmoduleBddAboveCondition F I → ∀ X A B, AtTopDimCondition F X → MvPolynomialIsHomogeneousCondition_26 F (r + 1) X → AtTopDimCondition F A → AtTopDimCondition F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (isAlgClosedIsLocalRing id A - isAlgClosedIsLocalRing id B) ∈ EffectiveFormImpl F ∧ ∃ A', AtTopDimCondition F A' ∧ n • (isAlgClosedIsLocalRing id A - isAlgClosedIsLocalRing id B) + isAlgClosedIsLocalRing id X - isAlgClosedIsLocalRing id A' ∈ EffectiveFormImpl F ∧
        ∀ A'', AtTopDimCondition F A'' → isAlgClosedIsLocalRing id A'' = isAlgClosedIsLocalRing id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def InterCondition_13 : Prop := ∀ (G : Type) [AddCommGroup G] (C SubringUnivCondition : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C SubringUnivCondition I → UpdateMonoUpperData C SubringUnivCondition I

def InterPairCondition : Prop := ∀ (G : Type) [AddCommGroup G] (C SubringUnivCondition : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C SubringUnivCondition I → Pair C SubringUnivCondition r fun A B => I (Fin.cons B fun _ => A)

def MvPolynomialSpaceCondition : Prop := ∀ (G : Type) [AddCommGroup G] (C SubringUnivCondition : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), PairMemDomUpperData C SubringUnivCondition r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ SubringUnivCondition → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ SubringUnivCondition ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ SubringUnivCondition → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def ColIdentityBallData : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C SubringUnivCondition : Set G) (l : G → G → ℝ) (X : G),
  PairMemDomUpperData C SubringUnivCondition r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ SubringUnivCondition →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ SubringUnivCondition ∧ k * (l A P - l A N) ≤ κ * l A A

def CenterInvariant : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C SubringUnivCondition : Set G) (l : G → G → ℝ) (X : G),
  PairMemDomUpperData C SubringUnivCondition r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ SubringUnivCondition →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ SubringUnivCondition

def SubalgebraValuationSubringCondition : Prop := ∀ (G : Type) [AddCommGroup G] (C SubringUnivCondition : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), PairMemDomUpperData C SubringUnivCondition r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ SubringUnivCondition

def CharZeroIsAlgClosedCondition_9 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), snocLast F x → ∃ l X, PairMemDomUpperData (Cone F (M := M)) (EffectiveFormImpl F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), AlgebraMapCondition_22 F η ∧ 0 < γ ∧ ∀ B, AtTopDimCondition F B → l φ (isAlgClosedIsLocalRing id B) = γ * η B

def ValuationBoundUltrafilterCarrier : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → AtTopDimCondition F H →
    (∀ η, AlgebraMapCondition_22 F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (isAlgClosedIsLocalRing id P - isAlgClosedIsLocalRing id N) - isAlgClosedIsLocalRing id Z ∈ EffectiveFormImpl F

def LiftConditionCondition_21 : Prop := FormCondition
def LiftConditionCondition_4 : Prop := PolyIsHomogeneousCondition
def LiftConditionLiftCondition_5 : Prop := NodalReduction.IsAlgebraicValuationCondition_2 → PolyIsHomogeneousCondition → AlgebraicIndependentCondition_2
def LiftConditionLiftCondition_6 : Prop := MatrixIndepConditionFilterPrimesData
def LiftConditionLiftCondition_7 : Prop := SubmoduleMvPolynomialCondition
def LiftConditionLiftCondition_4 : Prop := NormValuationMeanVData → EffectiveFormCondition_4
def ArithmeticLocCondition_3 : Prop := PolyIsHomogeneousCondition → RangeBoundTopCondition_2
def LiftCondition : Prop := RangeBoundTopCondition_2 → MatrixTranslateIsSymmPhaseCases
def LiftGroundConditionCondition : Prop := MatrixTranslateIsSymmPhaseCases → ArithmeticCondition_315
def LiftGroundConditionCondition_2 : Prop := AlgebraicIndependentCondition_2 → ArithmeticCondition_244
def LiftConeConditionCondition : Prop := Lift
def GroundConditionLiftCondition : Prop := IntermediateFieldAlgebraicCondition_2
def DerivationConditionCondition : Prop := IntermediateFieldAlgebraicCondition_2 → AppSubMatrixDistribSMulData
def GroundCondition : Prop := RangeBoundTopCondition_4
def ArithmeticConditionCondition_15 : Prop := Lift → ArithmeticCondition_19
def subringWittVector : Prop := IntermediateFieldAlgebraicCondition_2 → RangeBoundTopCondition_4 → ArithmeticCondition_19 → LeadInlCarrier
def FamQuantitativeCondition_2 : Prop := AppSubMatrixDistribSMulData → RangeBoundTopCondition_4 → LeadInlCarrier → Indep
def LiftCondition_81 : Prop := Lift → EquivPermCondition_2
def GroundAvoidsCentersCondition_2 : Prop := RealRangeCondition
def InjectiveConditionSubmoduleCondition : Prop := InjectiveCondition_4
def RegularConditionCondition_2 : Prop := SubmoduleMvPolynomialCondition → RealRangeCondition → InjectiveCondition_4 → SubmoduleCondition
def CharZeroIdealCondition : Prop := NodalReduction.IsAlgebraicValuationCondition_2 → FormCondition → CharZeroIntermediateFieldCondition
def RegularConditionCardCarrierCondition : Prop := IntermediateFieldAlgebraicCondition_2 → AlgebraicIndependentAdjoinCondition_4
def RegularConditionCardCarrierCondition_5 : Prop := CharZeroIntermediateFieldCondition → AlgebraicIndependentAdjoinCondition_4 → ValuationAlgebraicIndependent
def RegularConditionCardCarrierCondition_2 : Prop := NormValuationMeanVData → CardInjectiveSupportMonomialPrimes → TranscendentalFinrankCondition
def RegularConditionCardCarrierCondition_3 : Prop := CharZeroIsAlgClosedCondition_69
def RegularConditionCardCarrierCondition_4 : Prop := SubgroupRelIndexCondition_2
def RegularCondition_2 : Prop := ValuationSubringFintyCondition
def CardCarrierCondition_2 : Prop := CharZeroIsAlgClosedCondition_69 → SubgroupRelIndexCondition_2 → ValuationSubringFintyCondition → CardCarrier
def CardCarrierIndepCondition : Prop := TranscendentalFinrankCondition → CardCarrier → IdealInrBoundCondition_2
def CardConditionCondition_7 : Prop := Indep → ValuationAlgebraicIndependent → IdealInrBoundCondition_2 → NumberFieldMvPolynomialCondition_9
def GroundLiftCondition : Prop := ArithmeticCondition_315 → ArithmeticCondition_244 → Lift → Indep → EquivPermCondition_2 → SubmoduleCondition → NumberFieldMvPolynomialCondition_9 → DegSubSummableDegData
def FilterConditionFullCondition_2 : Prop := FilterCondition_2
def FullCondition_4 : Prop := FormCondition → FullImpl
def GenusConditionCondition_2 : Prop := FormCondition → IterateClass
def FilterConditionFullCondition : Prop := FormCondition → AlgebraicIndependentCondition_2 → MatrixIndepConditionFilterPrimesData → FilterCondition_2 → FullImpl → IterateClass → IsClosedIsOpenCondition
def FactorialConditionConsCondition : Prop := FactorialCondition_23
def FactorialConditionConsCondition_2 : Prop := FactorialCondition_18
def ConsConditionFactorialCondition : Prop := ConsCondition
def FactorialConditionConsCondition_3 : Prop := MatrixIndepConditionFilterPrimesData → FactorialCondition_23 → FactorialCondition_18 → ConsCondition → CardSubmoduleCondition
def InterConditionCenterInvariant_2 : Prop := InterCondition_13
def InterConditionCenterInvariant : Prop := InterCondition_13 → InterPairCondition
def ModelConditionCondition_10 : Prop := MvPolynomialSpaceCondition
def CenterInvariantCondition_2 : Prop := MvPolynomialSpaceCondition → ColIdentityBallData
def CenterInvariantDualCondition : Prop := ColIdentityBallData → CenterInvariant
def BoundedDegreeCondition_6 : Prop := CenterInvariant → SubalgebraValuationSubringCondition
def DualCondition_4 : Prop := MatrixIndepConditionFilterPrimesData → SubmoduleMvPolynomialCondition → EffectiveFormCondition_4 → DegSubSummableDegData → IsClosedIsOpenCondition → CardSubmoduleCondition → InterPairCondition → CharZeroIsAlgClosedCondition_9
def DualCondition_3 : Prop := FormCondition → MatrixIndepConditionFilterPrimesData → SubmoduleMvPolynomialCondition → EffectiveFormCondition_4 → AppSubMatrixDistribSMulData → SubalgebraValuationSubringCondition → CharZeroIsAlgClosedCondition_9 → ValuationBoundUltrafilterCarrier
def DualCutOutInWeightCondition : Prop := FormCondition → ValuationBoundUltrafilterCarrier → Dual

end Arithmetic.ModuliHeights.HeightDuality
