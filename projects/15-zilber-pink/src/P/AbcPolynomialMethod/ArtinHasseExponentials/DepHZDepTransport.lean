import P.AbcPolynomialMethod.ArtinHasseExponentials.DepHZ
import P.AbcPolynomialMethod.ArtinHasseExponentials.Matrix
import P.AbcPolynomialMethod.ArtinHasseExponentials.LowEval
import P.AbcPolynomialMethod.ArtinHasseExponentials.KeyEval
import P.AbcPolynomialMethod.ArtinHasseExponentials.IsomRelIdentity
import P.AbcPolynomialMethod.ArtinHasseExponentials.DepHE

namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison

theorem depHZDepTransport : PrimeNeZeroCondition_58 :=
  depHZ (depTransport matrixInProof_226 (keyEval_2 lowEval)) (depHE matrixInProof_226)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
