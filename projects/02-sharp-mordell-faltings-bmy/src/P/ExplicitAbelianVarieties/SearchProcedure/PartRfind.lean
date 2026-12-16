import P.ExplicitAbelianVarieties.ThetaFunctions.PullbackCategory
import P.ExplicitAbelianVarieties.GoodReduction.DimCondition
import P.ExplicitAbelianVarieties.SearchProcedure.ExplicitConstantsForm

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix AckCondition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def computableLePair (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsFormImpl n)) :=
  (Nat.rfind fun B => Part.some (decide (RangePiFinsetCondition T H B fun _ => True))).map (explicitConstantsForm T δ b k H)

def partExplicitConstantsForm_2 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsFormImpl n)) :=
  let S := towerConstFactorial (b + n) (factorialNatAbs T δ b) E
  let k := (factorialInProof_12 (b + n) S).factorial
  computableLePair T δ b k (factorialInProof_22 (b + n) (factorialNatAbs T δ b) S + 2 * denseInProof_2 b k ^ 2)

def partExplicitConstantsForm (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsFormImpl n)) :=
  partExplicitConstantsForm_2 T (factorialRange e C (b + n)) δ b

noncomputable def encodableEncode {K : intermediateFieldInProof_5} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : AlgebraicClosureCarrier :=
  (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsFormImpl.subInProof_8 {K : intermediateFieldInProof_5} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsFormImpl n) :
    AlgebraicNumbersCarrier :=
  (x.1.map (encodableEncode β), x.2.map (·.map (Prod.map (encodableEncode β) id)))

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
