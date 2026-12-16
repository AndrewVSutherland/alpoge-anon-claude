import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes
import P.CurvesOverFunctionFields.PlacesAndReductionData.ParRed

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal Classical

structure GroundImpl : Prop where
  aevalEqAlgebraMap : CardInjectiveSupportMonomialPrimes
  spanRange_3 : NormValuationMeanVData
  algebraicIndependentIdentity : ValuationDerivationCondition

namespace LocalImpl

def GenusRangeBoundCondition_4 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L),
  (∀ i, S.d i = 2 * genusImpl L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.wittVectorRangeBound i P = if ⟨i, P⟩ ∈ S.rangeBound then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.valuationIdentity (S.gen β) = (S.X β.1).K β.2 + S.wittVectorRangeBound β.1 β.2) ∧
  ∀ n E q, (∀ β ∈ S.rangeBound, E β.1 β.2 = 0) → (q ∈ S.mvPowerSeries_2 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.wittVectorRangeBound i + E i)) ∧ ∀ β ∈ S.rangeBound,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.topInProof β).2.val (q (S.topInProof β).1 * S.gen (S.topInProof β) ^ n))

def RedAlgebraMapCondition : Prop := FrameCondition_4 fun L _ F _ _ _ _ _ _ X b =>
  (∀ w z, ContinuousOnPtsCondition b w z → X.D z ≠ 0 ∧ ∀ f, w (X.D f / X.D z) ≤ w f) ∧
  ∀ (S : FintFieldAlgRedData L) (V : ValuationRedRedData F S), ValuationAlgebraMapInjRedData b V → ∀ i, ContinuousOnPtsCondition b (V.v i) (V.z i) ∧ (∀ f, ∃ c, V.v i f = b c) ∧
    ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → ContinuousOnPtsCondition b (V.v i) f

def RedCondition_2 : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X _ S M =>
  ∀ i f, M.v i f ≤ 1 → M.ratFuncEqTop X 1 (X.D f) i = (S.X i).D (M.red i f)

def IdealIsPrimeCondition : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 →
  Module.Finite Ω W → PeriodPairMatrixPrimData b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def AvoidsCenters : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ ξ, M.SubmoduleSubmoduleConditionCondition b β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 ∧
    M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) ∧
    (β ∈ S.rangeBound → M.v (S.topInProof β).1 (M.par β - algebraMap Ω F ξ) = b ξ)) ∧
  (β ∈ S.rangeBound → ∀ x, M.Over x β → x.valuationIdentity (M.par β) = 0) ∧
  ∀ a, a ≠ 0 → ∃ m : Ω →₀ ℤ, (∀ ξ ∈ m.support, M.SubmoduleSubmoduleConditionCondition b β ξ) ∧ ∀ x, M.Over x β → x.valuationIdentity a = m (x.val (M.par β)) ∧
    x.valuationIdentity (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = x.valuationIdentity a

def OverValuationIdentityCondition : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β u, (∀ x, M.Over x β → x.valuationIdentity u = 0) →
  M.v β.1 u = 1 → β.2.oneLeFinrank 1 (M.red β.1 u - 1) → M.One b β u

def TranscendentalSubfieldCondition : Prop := FrameConditionEtaleCoordinates fun _ Ω _ _ _ _ _ _ _ _ b S M => ∀ β, ∀ a ∈ M.idealMvPowerSeries β,
  ∃ (n : ℕ) (e : Ω) (c c' : ℕ → Ω) (u : _), b e ≤ 1 ∧ (∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) ∧ M.One b β u ∧
    a = (e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.topInProof β) ^ (k + 1))) * u

def OverRedCondition : Prop := FrameConditionEtaleCoordinates fun L Ω _ _ _ _ _ _ _ _ b _ M => ∀ β, (∃ x, M.Over x β) ∧ ∀ a ∈ M.idealMvPowerSeries β,
  β.2.oneLeFinrank 0 (M.red β.1 a) ∧ ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1

def Lift : Prop := FrameConditionEtaleCoordinates fun L _ _ _ _ _ _ _ _ _ _ S M => ∀ (β : S.endInProof) y, β.2.oneLeFinrank 0 y →
  ∃ a ∈ M.idealMvPowerSeries β, M.red β.1 a = y ∧ (β ∈ S.rangeBound → M.red (S.topInProof β).1 a = algebraMap L _ (β.2.val y))

def CountableCardCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.SubmoduleSubmoduleConditionCondition b β c →
  ∃ P : L → PlaceImpl Ω F, (∀ l, l ≠ 0 → M.Over (P l) β ∧ (P l).val (M.par β) = algebraMap L Ω l * c) ∧
    ∀ a, a ≠ 0 → ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).valuationIdentity a = 0 ∧ b ((P l).val a) = s

def FlatComapBoundMemSpanData : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.valuationIdentity (M.gen X β) = X.K x) ∧
  M.mvPolynomialEqEval_2 X (-1) β.1 (M.gen X β) = 1 ∧ M.mvPolynomialEqEval_2 X (-1) (S.topInProof β).1 (M.gen X β) = 1 ∧
    β.2.valuationIdentity (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β) = 0

def GroundRedConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_4
def GroundRedConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_4 → GenusRangeBoundCondition_2
def GroundRedConditionCondition_4 : Prop := FrameConditionValuationCondition
def GroundRedConditionCondition_5 : Prop := GroundImpl → RedAlgebraMapCondition
def GroundRedConditionCondition : Prop := GroundImpl → RedAlgebraMapCondition → RedCondition_2 ∧ ArithmeticCarrier_5
def GroundAvoidsCentersCondition : Prop := GroundImpl → RedAlgebraMapCondition → IdealIsPrimeCondition
def GroundAvoidsCentersCondition_8 : Prop := GroundImpl → OverSpecOpensData
def AvoidsCentersCondition : Prop := GroundImpl → OverSpecOpensData → AvoidsCenters
def ArithmeticAllDegreesFormCondition_3 : Prop := GroundImpl → RedAlgebraMapCondition → OverSpecOpensData → AvoidsCenters → OverValuationIdentityCondition
def GroundAvoidsCentersCondition_3 : Prop := GroundImpl → RedAlgebraMapCondition → OverSpecOpensData → AvoidsCenters → OverValuationIdentityCondition → MonomialOrderBasisCondition
def GroundAvoidsCentersCondition_9 : Prop := GroundImpl → FrameConditionValuationCondition → RedAlgebraMapCondition → OverSpecOpensData → MonomialOrderBasisCondition → TranscendentalSubfieldCondition
def GroundAvoidsCentersCondition_6 : Prop := GroundImpl → OverSpecOpensData → TranscendentalSubfieldCondition → OverRedCondition
def LiftConeConditionCondition : Prop := GroundImpl → OverSpecOpensData → AvoidsCenters → MonomialOrderBasisCondition → Lift
def ArithmeticConditionCondition_4 : Prop := GroundImpl → OverSpecOpensData → TranscendentalSubfieldCondition → OverRedCondition → ArithmeticCondition
def GroundAvoidsCentersCondition_2 : Prop := GroundImpl → OverSpecOpensData → AvoidsCenters → MonomialOrderBasisCondition → RealRangeCondition
def ProConditionAvoidsCentersCondition : Prop := GroundImpl → OverSpecOpensData → MonomialOrderBasisCondition → CountableCardCondition
def GroundAvoidsCentersCondition_7 : Prop := GroundImpl → OverSpecOpensData → MonomialOrderBasisCondition → OverRedCondition → CountableCardCondition → NumberFieldSmoothCurveCondition_29
def GroundAvoidsCentersCondition_5 : Prop := GroundImpl → OverSpecOpensData → AvoidsCenters → MonomialOrderBasisCondition → RangeBoundOverCondition
def GroundAvoidsCentersCondition_4 : Prop := GroundImpl → GenusRangeBoundCondition_2 → OverSpecOpensData → AvoidsCenters → RedCondition_2 → ArithmeticCarrier_5 → FlatComapBoundMemSpanData ∧ RangeBoundGenCondition_2
def GroundLiftCondition : Prop := GroundImpl → GenusRangeBoundCondition_2 → RedAlgebraMapCondition → FlatComapBoundMemSpanData → RangeBoundGenCondition_2 → DegSubSummableDegData
def GroundLiftCondition_2 : Prop := GroundImpl → GenusRangeBoundCondition_2 → RedAlgebraMapCondition → IdealIsPrimeCondition → OverRedCondition → Lift → DegSubSummableDegData → EtaleCoordinatesCondition_11
def LocalCondition : Prop := CardInjectiveSupportMonomialPrimes → PhaseMapZeroEvenPhaseData

end LocalImpl

structure ValuationSubringOverCondition_2 : Prop where
  skel : GenusRangeBoundCondition_2
  gaussSum : FrameConditionValuationCondition
  vertex : ArithmeticCarrier_5
  coord : OverSpecOpensData
  factor : MonomialOrderBasisCondition
  split : ArithmeticCondition
  inside : RealRangeCondition
  middle : NumberFieldSmoothCurveCondition_29
  parInProof_4 : RangeBoundOverCondition
  degree : DegSubSummableDegData
  fill : EtaleCoordinatesCondition_11
  move : PhaseMapZeroEvenPhaseData
  parInProof : RangeBoundGenCondition_2
  localInProof_2 : LocalImpl.RedAlgebraMapCondition
  localRedCondition : LocalImpl.RedCondition_2
  clear : LocalImpl.AvoidsCenters
  unit : LocalImpl.OverValuationIdentityCondition
  rangeEqTop : LocalImpl.FlatComapBoundMemSpanData

end Arithmetic.FunctionFieldCurves
