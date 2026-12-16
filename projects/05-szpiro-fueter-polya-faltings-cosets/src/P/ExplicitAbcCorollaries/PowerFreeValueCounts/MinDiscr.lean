module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RootCountMod

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

def minDiscr (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def minDiscr_2 (r H k : ℕ) : ℕ := (minDiscr r H * H) ^ k

def arithmeticExplicitInequalities_3 (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def arithmeticExplicitInequalities_15 (r H N : ℕ) : ℕ := arithmeticExplicitInequalities_3 2 (4 * r * N) * ((r + 1) * (H + 1))

def minDiscr_3 (r H k N Cb : ℕ) : ℕ :=
  r + arithmeticExplicitInequalities_15 r H N * (Cb + 5 * (minDiscr_2 r H 2 * arithmeticExplicitInequalities_3 r 100)) +
    5 * (minDiscr_2 r H k * arithmeticExplicitInequalities_3 r 100)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
