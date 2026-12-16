import P.NumberFieldHouses.RestrictionOfScalars.CardLeFinrank
import P.NumberFieldHouses.RestrictionOfScalars.CardLePadicValInt
import P.NumberFieldHouses.RestrictionOfScalars.FinrankLeCard

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

theorem primeLift : SubConditionCondition_2 := fun prime lift _ _ _ =>
  ⟨fun P s => cardLeFinrank_6 P s, fun P => finrankLeCard_6 lift P,
    fun P a s ha hs => cardLePadicValInt prime P a s ha hs⟩

end Arithmetic.AllDegreesForm
