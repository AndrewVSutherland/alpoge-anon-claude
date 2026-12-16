import Statements.BogomolovMiyaokaYauDefinitions
import P.ArithmeticMiyaokaYau.NodalCharts.FibreIdentities
import P.ArithmeticMiyaokaYau.NodalCharts.ComputableBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYauProof

theorem theoremProved : BogomolovMiyaokaYau.Statement :=
  EqRestrictBoundsWithTheory.iff.mpr ⟨Arithmetic.Parshin.SchemeSetting.computableBounds,
    Arithmetic.Parshin.SchemeSetting.modelIdentities.1,
    Arithmetic.Parshin.SchemeSetting.modelIdentities.2.1,
    Arithmetic.Parshin.SchemeSetting.modelIdentities.2.2.1,
    Arithmetic.Parshin.SchemeSetting.modelIdentities.2.2.2,
    Arithmetic.Parshin.SchemeSetting.fibreIdentities,
    Arithmetic.Parshin.SchemeSetting.globalModel⟩

end BogomolovMiyaokaYauProof
