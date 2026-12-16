import P.CurvesOverFunctionFields.LocalNodalReduction.Ground

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal Classical

def FintFieldAlgRedData.ArithmeticOrderCarrier {L : Type} [Field L] (S : FintFieldAlgRedData L) (ε : L) (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) (γ : ∀ β : S.endInProof, S.K β.1) :
    Set (∀ i, S.K i) := {q | (∀ i, q i ∈ pImpl L (E i)) ∧ ∀ β ∈ S.rangeBound,
      β.2.val (q β.1 * γ β) = ε * (S.topInProof β).2.val (q (S.topInProof β).1 * γ (S.topInProof β))}

def FintFieldAlgRedData.OrderDualCondition {L : Type} [Field L] (S : FintFieldAlgRedData L) (T : Set S.ι) : Prop := ∀ β ∈ S.rangeBound, β.1 ∈ T → (S.topInProof β).1 ∉ T

def EtaleCoordinates.grpOver {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)
    (s : S.ι → Ω) (G : S.endInProof → F) (β : S.endInProof) : S.K β.1 := M.red β.1 ((s β.1)⁻¹ • G β)

namespace VertexZpowNeZeroTheory

def EndImageCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (E : EqnLocallyOpensToBaseData k F)
  (Z : Finset (PlaceImpl k F)) (γ : PlaceImpl k F → F) (c : PlaceImpl k F → k), (∀ P ∈ Z, γ P ≠ 0 ∧ P.valuationIdentity (γ P) = E P) →
    2 * (genusImpl k F : ℤ) - 2 + Z.card < E.asIdealEqP → ∃ q ∈ pImpl k E, ∀ P ∈ Z, P.val (q * γ P) = c P

def RangeBoundValuationIdentityCondition_2 : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (ε : L) (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i))
  (γ : ∀ β : S.endInProof, S.K β.1) (T : Set S.ι), ε * ε = 1 → (∀ β ∈ S.rangeBound, γ β ≠ 0 ∧ β.2.valuationIdentity (γ β) = E β.1 β.2) →
    S.OrderDualCondition T → (∀ i ∈ T, 2 * (genusImpl L (S.K i) : ℤ) - 2 < (E i).asIdealEqP) → (∀ i ∉ T, S.d i < (E i).asIdealEqP) →
      2 * (finrank L (Submodule.span L (S.ArithmeticOrderCarrier ε E γ)) : ℤ) = ∑ i, (2 * (E i).asIdealEqP - S.d i)

def NumberFieldFinrankCondition_12 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ _ S M => ∀ (s : S.ι → F) (W : Submodule Ω F)
  (U : Submodule L (∀ i, S.K i)), s ≠ 0 → Module.Finite Ω W → Module.Finite L U →
  (∀ q ∈ W, (∀ i, M.v i (q * s i) ≤ 1) → (fun i => M.red i (q * s i)) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ q ∈ W, ∀ i, M.v i (q * s i) ≤ 1 ∧ M.red i (q * s i) = y i)

def RangeBoundTopCondition_4 : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.endInProof → F)
  (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)), (∀ i, s i ≠ 0) →
  (∀ β ∈ S.rangeBound, G (S.topInProof β) = G β ∧ M.v β.1 (G β) = b (s β.1) ∧ β.2.valuationIdentity (M.grpOver s G β) = E β.1 β.2) →
    ∃ D : EqnLocallyOpensToBaseData Ω F, D.asIdealEqP = ∑ i, (E i).asIdealEqP ∧ (∀ β ∈ S.rangeBound, ∀ x, M.Over x β → D x = x.valuationIdentity (G β)) ∧
      (∀ x, M.sp x ∉ S.rangeBound → E (M.sp x).1 (M.sp x).2 = 0 → D x = 0) ∧
      ∀ a ∈ pImpl Ω D, (∀ i, M.v i (s i • a) ≤ 1) → (fun i => M.red i (s i • a)) ∈ S.ArithmeticOrderCarrier 1 E (M.grpOver s G)

def CharZeroInjectiveCondition : Prop := FrameConditionEtaleCoordinates fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (s : S.ι → Ω) (G : S.endInProof → F) (T : Set S.ι)
  (Z : Finset S.endInProof) (y : ∀ i, S.K i), (∀ i, s i ≠ 0) → (∀ β ∈ S.rangeBound, G (S.topInProof β) = G β ∧ M.v β.1 (G β) = b (s β.1)) →
  S.OrderDualCondition T → (∀ i ∈ T, 2 * (genusImpl L (S.K i) : ℤ) - 2 < ∑ β ∈ S.rangeBound with β.1 = i, β.2.valuationIdentity (M.grpOver s G β)) →
  (∀ β ∈ S.rangeBound, β.2.oneLeFinrank 0 (y β.1 * M.grpOver s G β) ∧
    β.2.val (y β.1 * M.grpOver s G β) = (S.topInProof β).2.val (y (S.topInProof β).1 * M.grpOver s G (S.topInProof β))) →
  (∀ β ∉ S.rangeBound, β.1 ∈ T ∨ β ∈ Z → β.2.oneLeFinrank 0 (y β.1)) →
    ∃ a : F, (∀ i, M.v i (s i • a) ≤ 1 ∧ M.red i (s i • a) = y i) ∧
      (∀ β ∈ S.rangeBound, ∀ x, M.Over x β → x.oneLeFinrank 0 (a * G β)) ∧
      ∀ β ∉ S.rangeBound, β.1 ∈ T ∨ β ∈ Z → ∀ x, M.Over x β → x.oneLeFinrank 0 a

def SSupUnivCondition : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X b _ M => ∀ n ≥ (0 : ℤ), ∀ q ∈ X.R n 0,
  (∀ w z, ContinuousOnPtsCondition b w z → w (q / X.D z ^ n) ≤ sSupInProof X n b q) ∧ sSupInProof X n b q = Finset.univ.sup fun i => M.mvPolynomialEqEval_2 X n i q

def RangeBoundPushCondition_2 : Prop := FrameConditionEtaleCoordinates fun _ Ω F _ _ _ _ _ _ X _ S M => ∀ (n : ℤ) (E : EqnLocallyOpensToBaseData Ω F),
  (∀ x, E x ≠ 0 → M.sp x ∉ S.rangeBound) → ∀ q ∈ X.R n E, (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) → M.ratFuncEqTop X n q ∈ S.mvPowerSeries_2 n (M.push E)

def GenTopCondition : Prop := FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β (n : ℤ) q,
  M.v β.1 (q * M.gen X β ^ n) = M.mvPolynomialEqEval_2 X n β.1 q ∧ M.v (S.topInProof β).1 (q * M.gen X β ^ n) = M.mvPolynomialEqEval_2 X n (S.topInProof β).1 q ∧
  (q ≠ 0 → ∀ x, M.Over x β → x.valuationIdentity (q * M.gen X β ^ n) = x.valuationIdentity q + n * X.K x) ∧
  ∃ u, u ≠ 0 ∧ β.2.valuationIdentity u = 0 ∧ (β ∈ S.rangeBound → β.2.val u = 1) ∧
    (M.mvPolynomialEqEval_2 X n β.1 q ≤ 1 → M.red β.1 (q * M.gen X β ^ n) = M.ratFuncEqTop X n q β.1 * S.gen β ^ n * u)

def FrameValuationCondition_3 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F)
  (j : CommAlgebraMapNeTopData Ω F F), j.σ X.x = X.x → (∀ f, X.D (j.σ f) = j.σ (X.D f)) ∧ (∀ n, ∀ q ∈ X.R n 0, j.σ q ∈ X.R n 0) ∧
    ∀ n (b b' : Valuation Ω ℝ≥0), (∀ c, b' c = b (j.τ c)) → ∀ q, sSupInProof X n b' q = sSupInProof X n b (j.σ q)

def PrimeCharPCondition : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ W : Submodule Ω F, Module.Finite Ω W →
  (∀ γ, ∀ q ∈ W, C.ρ γ q ∈ W) → ∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = W ∧
    LinearIndependent Ω e ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) ↔ ∀ i, a i ∈ C.N.1

def FrameGenusCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F) (r : ℕ)
  (e : Fin r → F), LinearIndependent Ω e → (Matrix.of fun i j : Fin r => X.D^[i] (e j)).det ≠ 0

def GenusConditionCondition_6 : Prop := GenusCondition fun L _ F _ _ _ _ _ _ t C => ∀ f : F, f ≠ 0 →
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ w, ContinuousOnPtsCondition b.1 w C.X.x → w f = 1

def GenusConditionLinearIndependent : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ (r : ℕ) (e : Fin r → F),
  LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) → CharZeroIsHomogeneousCondition fun b => UnivSupCondition b.1 (C.ν n b) e

def GenusConditionCondition_26 : Prop := GenusCondition fun _ _ _ _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), PeriodPairMatrixPrimData b.1 (C.ν n b) (C.X.R n 0) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0, q * q' ∈ C.X.R (n + n') 0 ∧
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q'

def ProjectiveVarietiesCondition_2 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (A : Set V) (r : ℕ)
  (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ q ∈ A, ∃ a : Fin r → Ω, (∀ i, b (a i) ≤ 1) ∧ q = ∑ i, a i • e i) → UnivSupCondition b (expLen b A) e

def GenusConditionSubmoduleCondition_2 : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => ∀ b, ∀ n ≥ (0 : ℤ), ∃ (r : ℕ) (e : Fin r → F),
  Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧ (∀ i, C.ν n b (e i) ≤ 1) ∧
    UnivSupCondition b.1 (C.hat n b) e ∧ ∀ a : Fin r → Ω, (∀ γ, C.ρ γ (∑ i, a i • e i) = ∑ i, a i • e i) → ∀ i, a i ∈ C.N.1

def GenusConditionCondition_25 : Prop := GenusCondition fun _ Ω _ _ _ _ _ _ _ _ C => ∀ n ≥ (0 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0,
  C.ν n b q ≤ C.hat n b q ∧ ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c) ∧
  (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b', b.MatrixAlgCondition γ b' → C.ν n b' q = C.ν n b (C.ρ γ q) ∧ C.hat n b' q = C.hat n b (C.ρ γ q)) ∧
  ∀ n' ≥ (0 : ℤ), ∀ q' ∈ C.X.R n' 0, C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def EndConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → EndImageCondition
def GroundCondition_15 : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_2 → EndImageCondition → RangeBoundValuationIdentityCondition_2
def GroundCondition_16 : Prop := CardInjectiveSupportMonomialPrimes → GenusRangeBoundCondition_2 → RangeBoundValuationIdentityCondition_2 → RangeBoundGenusCondition
def ArithmeticCondition_39 : Prop := GroundImpl → ValuationSubringOverCondition_2 → NumberFieldFinrankCondition_12
def GroundCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundTopCondition_4
def FinrankConditionCutOutInWeight_2 : Prop := GroundImpl → ValuationSubringOverCondition_2 → RangeBoundValuationIdentityCondition_2 → NumberFieldFinrankCondition_12 → RangeBoundTopCondition_4 → CharZeroInjectiveCondition
def GroundCondition_17 : Prop := GroundImpl → ValuationSubringOverCondition_2 → GenTopCondition
def GroundCondition_30 : Prop := GroundImpl → ValuationSubringOverCondition_2 → GenTopCondition → SSupUnivCondition
def GroundValConditionCondition_3 : Prop := GroundImpl → ValuationSubringOverCondition_2 → GenTopCondition → RangeBoundPushCondition_2
def GroundValConditionCondition : Prop := GroundImpl → ValuationSubringOverCondition_2 → NumberFieldFinrankCondition_12 → SSupUnivCondition → RangeBoundPushCondition_2 → RangeBoundGenusCondition → SubgroupCoreConditionCondition ∧ ValuationSubringFintyCondition
def GroundValConditionCondition_2 : Prop := GroundImpl → ValuationSubringOverCondition_2 → GenTopCondition → SSupUnivCondition → MonotoneColIsModularLatticeData
def ValConditionGroundCondition : Prop := CardInjectiveSupportMonomialPrimes → FrameValuationCondition_3
def AbcRelativeFixedDegreeCondition : Prop := NormValuationMeanVData → PrimeCharPCondition
def ValCondition_7 : Prop := CardInjectiveSupportMonomialPrimes → FrameGenusCondition
def GroundCondition_9 : Prop := GroundImpl → FrameConditionValuationCondition → GenusConditionCondition_6
def GroundCondition_4 : Prop := GroundImpl → ValuationSubringOverCondition_2 → GenusConditionEtaleCoordinates_2 → SSupUnivCondition → FrameGenusCondition → GenusConditionCondition_6 → GenusConditionLinearIndependent
def GroundCondition_3 : Prop := GroundImpl → ValuationSubringOverCondition_2 → GenusConditionEtaleCoordinates_2 → SSupUnivCondition → GenusConditionCondition_26
def FinrankConditionCutOutInWeight : Prop := ProjectiveVarietiesCondition_2
def GroundCondition_33 : Prop := GroundImpl → FrameValuationCondition_3 → PrimeCharPCondition → GenusConditionCondition_26 → ProjectiveVarietiesCondition_2 → GenusConditionSubmoduleCondition_2
def GroundCondition_2 : Prop := GroundImpl → FrameValuationCondition_3 → GenusConditionCondition_26 → GenusConditionSubmoduleCondition_2 → GenusConditionCondition_25
def GroundCondition_13 : Prop := GroundImpl → FrameValuationCondition_3 → PrimeCharPCondition → GenusConditionLinearIndependent → GenusConditionCondition_26 → ProjectiveVarietiesCondition_2 → GenusConditionSubmoduleCondition_2 → GenusConditionCondition_25 → GenusConditionSubmoduleCondition

end VertexZpowNeZeroTheory

structure SpaceContinuousOnCondition : Prop where
  formsImpl : SubgroupCoreConditionCondition
  heightInProof_11 : RangeBoundGenusCondition
  gEqInl : ValuationSubringFintyCondition
  chains : MonotoneColIsModularLatticeData
  eval : VertexZpowNeZeroTheory.EndImageCondition
  redInProof_12 : VertexZpowNeZeroTheory.RangeBoundValuationIdentityCondition_2
  reduce : VertexZpowNeZeroTheory.NumberFieldFinrankCondition_12
  twist : VertexZpowNeZeroTheory.CharZeroInjectiveCondition
  redInProof : VertexZpowNeZeroTheory.GenTopCondition
  sSupInProof : VertexZpowNeZeroTheory.SSupUnivCondition
  redInProof_7 : VertexZpowNeZeroTheory.FrameValuationCondition_3

end Arithmetic.FunctionFieldCurves
