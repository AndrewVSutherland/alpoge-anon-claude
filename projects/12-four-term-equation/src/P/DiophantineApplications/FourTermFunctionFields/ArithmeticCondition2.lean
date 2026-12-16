import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

def PrimrecSuccCondition_4 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) →
  (∀ x d m i, (C.S x).w d (u m) < maxCoordinateValuation ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = maxCoordinateValuation ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ primrecSucc L = 0 ∧ ∀ x, (∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) →
    (∀ i j, i ≠ j → (C.S x).finsuppStrictBound (subringIdentity D (u i / u j)) = L) ∧ (C.S x).finsuppStrictBound (gam D u) ≤ (C.S x).finsuppStrictBound 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).finsuppStrictBound (natDegreeIdentity D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def SubmonoidEndCondition_4 : Prop := submonoidEnd_2 fun {K F} _ _ _ D u => IsCurveFunctionField K F → PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : ValuationEvalCondition D B T) L Θ, subringIdentityPderivDivisibility D u ⊆ B → (∀ δ q, univImageUniv_2 D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, PrimrecSuccOneCondition u (C.S x) L Θ ∧ IsNeronIsProperCondition u (C.S x) L Θ) →
    (∃ x d v, PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < maxCoordinateValuation v u ∧
      (v (u 2) = v (u 3) → v (subringIdentity D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, valuationIdentity v u i = 0 ∨ valuationIdentity v u i = 8) ∨
      ∀ x, DirPrimrecSuccCondition u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ PrimrecSuccCondition u (C.S x) Θ d
def PlaceMaxCondition_2 : Prop := placeMax → PrimCondition → PrimrecSuccCondition_4
def ArithmeticCondition_287 : Prop := PrimrecSuccMaxCondition → SubmonoidEndCondition_4

end Arithmetic.FourTermFunctionFields
