import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace FunctionFieldLtIffNeTheory
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : Value q f a) (h' : Value q g b) : Value q (f * g) (a * b) := mapMul_2 q h h'

theorem pow (h : Value q f a) (m : ℕ) : Value q (f ^ m) (a ^ m) := mapPow q h m

theorem fderivIdentity (h : Value q f a) (h' : a ≠ 0) : Value q f⁻¹ a⁻¹ := mapMulMapOne q locInProof_2.restrictInProof h h'

theorem isomorphicImpl (h : Value q f a) (h' : Value q g b) (e : f = g) : a = b :=
  aEqB_62 q locInProof_2.restrictInProof h (e ▸ h')

theorem zModIff (h : Value q f a) : f ∈ localRing (comapAlgebraMap q) := fMemLocalRing q h

theorem ex (h : f ∈ localRing (comapAlgebraMap q)) : ∃ a, Value q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem evalIff_8 (h : Value q f a) : a ≠ 0 ↔ IsUnitAt (comapAlgebraMap q) f := by
  obtain ⟨φ, hφ, hConstantCoeffEqZero⟩ := (locInProof_2.restrictInProof X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact hConstantCoeffEqZero _

theorem fieldIdentity {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : IsFrame (comapAlgebraMap q) s u) :
    ∃ a : Fin n → L, (∀ i, Value q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (evalIff_8 (ha i)).2 hi⟩

end FunctionFieldLtIffNeTheory
end Arithmetic.FunctionFieldValuations.SubringMapsCondition
