import P.NumberFieldHouses.IdealNormBounds.Tower

namespace Arithmetic.E.PosMatrixSubData

def PrimrecCondition : Prop := Primrec₂ fun a b : ℕ => a ^ b

def PrimcodableComputableCondition : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def PrimcodableComputableCondition_2 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def ComputableTowerCondition : Prop := Computable₂ towerImpl

def TowerCondition_12 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ towerImpl m n ∧ (m ≤ m' → n ≤ n' → towerImpl m n ≤ towerImpl m' n') ∧
    towerImpl m (towerImpl m' n) = towerImpl (m + m') n ∧
    ∀ a b : ℕ, a ≤ towerImpl m n → b ≤ towerImpl m n →
      a + b ≤ towerImpl (m + 3) n ∧ a * b ≤ towerImpl (m + 3) n ∧ a ^ b ≤ towerImpl (m + 3) n

end Arithmetic.E.PosMatrixSubData
