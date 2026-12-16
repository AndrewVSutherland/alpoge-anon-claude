module
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

namespace AbcStatement

def NaturalInequalityAtTowerCondition_3 : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ)

def RelativeInequalityAtTowerCondition_2 : Prop := ∀ d t : ℕ, RelativeInequalityAt d (1 / (t + 1)) (tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement
