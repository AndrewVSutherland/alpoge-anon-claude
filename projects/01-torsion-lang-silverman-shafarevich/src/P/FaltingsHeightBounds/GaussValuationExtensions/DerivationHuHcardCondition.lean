module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.UpdateCondition
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev DepSubalgebraEndDegreeDepData (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def huHcard (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : DepSubalgebraEndDegreeDepData v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def PrimeCharPCondition_121 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def SubfieldClosureCondition_3 : Prop := PrimeIsPrimitiveRootCondition → ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : ValuationPlaceFrameData s v T), Subfield.closure (Set.range (fun y : DepSubalgebraEndDegreeDepData v => y ^ s.p) ∪
    Set.range fun i => huHcard v (T i) (h.frame.mem i)) = ⊤

def DerivationHuHcardCondition : Prop := CharZeroMatrixCondition → ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : OrthonormalCondition v T), ArithmeticCondition_4 s v → ∃ D : Fin g → Derivation ℤ (DepSubalgebraEndDegreeDepData v) (DepSubalgebraEndDegreeDepData v),
    (∀ i j, D i (huHcard v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D AlgebraicClosureCarrier F f = ∑ j, a j • KaehlerDifferential.D AlgebraicClosureCarrier F (T j) →
        ∀ j, D j (huHcard v f hf) = huHcard v (a j) (ha j)

end Arithmetic.AbelianHeights.Dual.UpdateCondition
