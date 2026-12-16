module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NaturalRadicalIocCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

def arithmeticExplicitInequalities_4 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def factorialInProof_60 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_4 T k (Nat.factorial (k + 1)) j + 1

def arithmeticExplicitInequalities_30 (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def factorialInProof_71 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_30 (factorialInProof_60 T) k j

def arithmeticExplicitInequalities_31 (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def arithmeticExplicitInequalities_13 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := arithmeticExplicitInequalities_31 (arithmeticExplicitInequalities_4 T) d H j

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
