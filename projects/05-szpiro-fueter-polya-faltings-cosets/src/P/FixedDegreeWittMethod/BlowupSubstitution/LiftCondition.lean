module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded
public import P.FixedDegreeWittMethod.BlowupSubstitution.Frame

@[expose] public section

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide

def LiftCondition_13 (size : ℕ → ℕ) : Prop :=
  ∀ (zilberPinkHeightsIdentity : ℕ → ℕ) (finrankBound_3 : ℕ → ℕ → ℕ), ModelCardCondition zilberPinkHeightsIdentity finrankBound_3 → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, zilberPinkHeightsIdentity (size b) ≤ G b) →
    MvPolynomialCardCondition_4 d G fun b m => 2 * finrankBoundSize size finrankBound_3 b m

theorem abcStatementGtSize {zilberPinkHeightsIdentity size G : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hV : ModelCardCondition zilberPinkHeightsIdentity finrankBound_3) (hF : LiftCondition_13 size)
    (hS : FinrankBoundMonotoneCondition) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, zilberPinkHeightsIdentity (size b) ≤ G b)
    (hD : ArithmeticSubmoduleMatrixCondition_2 G) (hZImpl : NumberFieldFinrankCondition_28 G) (hH : NumberFieldLmulCharpolyCondition_2 G) (hA : NumberFieldLmulCharpolyCondition_3 G) (hP : NumberFieldIsGaloisCondition_2)
    (hX : NumberFieldIsPrimitiveRootCondition) (hM : ArithmeticSubmoduleMatrixCondition_4) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (finrankBound_6 G (fun b m => 2 * finrankBoundSize size finrankBound_3 b m) d n) :=
  hS d G _ hG h₅ hD hZImpl hH hA (hF zilberPinkHeightsIdentity finrankBound_3 hV d G hk) hP hX hM n

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
