import P.ExplicitAbelianVarieties.GoodReduction.XIdentityAlgebraicNumbersCondition

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open NumberField IntermediateField

abbrev AlgebraicNumbersCarrier : Type := List AlgebraicClosureCarrier × List (List (AlgebraicClosureCarrier × List ℕ))

def XIdentityGetCondition {K : intermediateFieldInProof_5} (x : AlgebraicNumbersCarrier) (A : OverSpecGrpData K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : MatrixLinearIndependentCondition A.X (Fin x.1.length), c.AevalIdentityCondition (0 : AlgebraMapCarrier_2 A).specInProof_2 x.1.get ∧
    ∀ y : Fin x.1.length → AlgebraicClosureCarrier, (∃ P : AlgebraMapCarrier_2 A, c.AevalIdentityCondition P.specInProof_2 y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def DimCondition_2 (b n : ℕ) {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) : Prop :=
  topologicalKrullDimUnbotD A ≤ b ∧ ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p → RangePointsCondition A w

end ExplicitAbelianVarieties
