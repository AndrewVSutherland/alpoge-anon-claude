import P.NumberFieldHouses.IdealNormBounds.ComputableArithmeticCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic

theorem coeffIdentityComputable : ComputableBlockSizeCondition := fun _ _ =>
  coeffMemW (coeffMemW (computableGtC 32) (computableGtPow (coeffIdentity Computable.id (computableGtC 1)) (computableGtC 2)))
    (coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (computableGtC 128) (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) (computableGtC 2)))
      (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) (computableGtC 5))) (coeffMemW (computableGtC 16) (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) (computableGtC 5))))
      (coeffMemW (computableGtC 16) (computableGtPow (coeffIdentity Computable.id (computableGtC 1)) (computableGtC 3))))

end Arithmetic.E.PosMatrixSubData
