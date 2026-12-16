import P.AbcPolynomialMethod.WittCoordinatePolynomials.UltrafilterNumberFieldCondition
import Mathlib

section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module AbcStatement Filter

def mvPolynomialIffEval {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.CharZeroCondition_4 i w f then 𝒮.𝔸.val i (m f a) else 0

def surjectiveIffValuation (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
