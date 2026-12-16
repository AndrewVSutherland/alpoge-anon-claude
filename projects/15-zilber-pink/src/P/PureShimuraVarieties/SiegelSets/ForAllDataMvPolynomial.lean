import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura PureShimura.Dt K K.P
open AutomorphicForms (StarCastGtCondition cardEqT)

theorem forAllDataMvPolynomial {F : ℕ → ℕ} (g : submoduleCompletion F) : IntermediateFieldCountableCondition (casesZero F) := by
  intro D R b h l
  have := SubringEqvCondition.monoMvPolynomial ForAllDataInProof.intermediateFieldSubalgebraGt g h.1
  have : Dd (monoMvPolynomial g h.1) D 0 := ⟨h⟩
  have k : (monoMvPolynomial g h.1).mvPolynomialInProof_3 95 ≤ b := powBoundInProof_31 g l
  refine ⟨eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k, eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k, eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k,
    eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k, eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k, eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k, eqvAddSubmonoid (mvPolynomialValuationSubring (monoMvPolynomial g h.1) 95) k⟩

end PureShimuraBounds.SiegelSetBounds
