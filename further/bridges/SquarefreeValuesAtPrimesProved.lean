import Statements.SquarefreeValuesAtPrimes
import P.DiophantineApplications.PowerFreeValueDensities.IntegerAndPrimeArguments

namespace SquarefreeValuesAtPrimesProof

theorem LocallySquarefreeOnUnits_agree :
    @SquarefreeValuesAtPrimes.LocallySquarefreeOnUnits =
      @Arithmetic.PolynomialAbcCorollaries.LocallySquarefreeOnUnits := rfl

theorem theoremProved : SquarefreeValuesAtPrimes.Statement := by
  unfold SquarefreeValuesAtPrimes.Statement
  rw [LocallySquarefreeOnUnits_agree]
  exact fun _ hsep hr hl =>
    Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.infinite_prime_squarefree_eval hsep hr hl

end SquarefreeValuesAtPrimesProof
