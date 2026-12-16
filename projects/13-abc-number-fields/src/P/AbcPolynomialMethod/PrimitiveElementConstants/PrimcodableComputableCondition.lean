import P.AbcPolynomialMethod.PrimitiveElementConstants.Tower

namespace Arithmetic.E.PosMatrixSubData

def PrimrecCondition : Prop := Primrec₂ fun a b : ℕ => a ^ b

def PrimcodableComputableCondition : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end Arithmetic.E.PosMatrixSubData
