import P.EffectiveHeightBounds.FueterPolyaRationalCase.NoRatPairing
import P.DiophantineApplications.CurveFunctionFields.SumOfTwoBounds
import P.EffectiveHeightBounds.FueterPolyaRationalCase.DenDenNz

namespace Arithmetic.Deduction.RationalValues

theorem rationalCase_noRatPairing : NoRatPairing := noRatPairing arithmeticInProof_261 arithmeticSimpleMatrix degreeLeGenus

theorem rationalCase_ratInjective : ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A) :=
  fun A h => denDenNz A (h ▸ algebraMapIff)

end Arithmetic.Deduction.RationalValues
