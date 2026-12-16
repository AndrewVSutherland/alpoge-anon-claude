module
public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
public import P.DiophantineApplications.EffectiveNumberFieldBounds.IsAnchorFamily
public import P.DiophantineApplications.ConsecutiveSquareValues.PairConditionCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open HeightOneSpectrumIsDedekindDomainTheory

theorem corollariesInProof_402 {M : ℕ} (h : BuchiBound M) : CorollariesCondition_39 := ⟨M, h⟩

theorem corollariesInProof_352 {M : ℕ → ℕ} (h : MonicPowerfulValuesBound M) : MonicNatDegreeCondition_9 :=
  fun r hr => ⟨M r, h r hr⟩

theorem corollariesInProof_511 {M : ℕ → ℕ} (h : MonicPowerValuesBound M) : MonicNatDegreeCondition_7 :=
  fun r hr => ⟨M r, h r hr⟩

theorem corollariesInProof_433 {M : ℕ → ℕ} (h : SeparableSquareValuesBound M) : SubmoduleConditionDetCondition.SeparableNatDegreeCondition_3 :=
  fun r hr => ⟨M r, h r hr⟩

theorem corollariesInProof_415 {M : ℕ → ℕ} (h : SquareValuesBound M) :
    SubmoduleConditionDetCondition.IsSquareNatDegreeCondition_2 :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem corollariesInProof_437 {M : ℕ} (h : CubicSquareProgressionBound M) :
    SubmoduleConditionDetCondition.SeparableNatDegreeCondition_4 := ⟨M, h⟩

def NumberFieldCondition_40 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (FinrankCondition_6 F B → FormConditionCondition_3 F) ∧
      (FinrankCondition_7 F B → FormConditionCondition_4 F)) ∧
    ∀ B, PolynomialNatDegreeCondition_5 B → PolynomialNatDegreeCondition_21

def CorollariesCondition_423 : Prop :=
  ∀ B, (EuclideanSpaceDistConditionCondition_2 B → EuclideanSpaceDistConditionCondition_8) ∧ (EuclideanSpaceDistConditionCondition B → EuclideanSpaceDistConditionCondition_4)

def CorollariesCondition_308 : Prop :=
  ∀ B, (AnchoredLineCircleOrCard B → EuclideanSpaceDistConditionCondition_7) ∧ (AnchoredOnAlgebraicCurve B → EuclideanSpaceDistConditionCondition_3)

theorem impLeft {B : ℕ → ℕ} (h : AnchoredLineCircleExceptionHeight B) :
    AnchoredLineCircleOrHeight B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def CorollariesCondition_287 : Prop :=
  ∀ B, (AnchoredLineCircleOrHeight B → EuclideanSpaceDistConditionCondition_7) ∧ (AnchoredPorous B → EuclideanSpaceDistConditionCondition_5) ∧
    (EuclideanSpaceCondition B → EuclideanSpaceDistConditionCondition_6)

def CorollariesCondition_355 : Prop :=
  (∀ B, (InjectiveExceptionalCondition B → InjectiveMvPolynomialCondition_4) ∧ (InjectiveExceptionalCondition_2 B → InjectiveMvPolynomialCondition_3)) ∧
    ∀ b, ExceptionalCondition b → MvPolynomialEvalCondition_27

end Corollaries.EffectiveNumberFieldBounds
