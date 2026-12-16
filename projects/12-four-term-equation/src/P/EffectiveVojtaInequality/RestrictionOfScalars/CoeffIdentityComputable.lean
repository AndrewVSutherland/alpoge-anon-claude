import P.NumberFieldHouses.IdealNormBounds.ComputableArithmeticCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic Arithmetic.modularFormCard

theorem computableComputableGt_4 : ComputableLamIdentityCondition := fun _ _ s _ _ hm hk =>
  have cl := computableGtLamIdentity s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem computableInProof_30 : ComputableMatrixCondition_7 := fun _ _ _ _ _ hc hJImpl hQ => computableGtMatrix_2 hc Computable.fst Computable.snd hJImpl hQ

theorem coeffIdentityComputable : ComputableBlockSizeCondition := fun _ _ =>
  coeffMemW (coeffMemW (computableGtC 32) (computableGtPow (coeffIdentity Computable.id (computableGtC 1)) (computableGtC 2)))
    (coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (computableGtC 128) (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) (computableGtC 2)))
      (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) (computableGtC 5))) (coeffMemW (computableGtC 16) (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) (computableGtC 5))))
      (coeffMemW (computableGtC 16) (computableGtPow (coeffIdentity Computable.id (computableGtC 1)) (computableGtC 3))))

theorem coeffIdentityComputable_3 : ComputableConstantTupleCondition := fun _ _ =>
  computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (coeffIdentity Computable.id (computableGtC 4))))

theorem coeffIdentityComputable_4 : ComputableArithmeticCondition := fun _ _ =>
  coeffMemW (computableGtC 100) (coeffIdentity (coeffMemW (computableGtC 100) (computableGtPow (coeffIdentity Computable.fst (computableGtC 1)) (computableGtC 3)))
    (coeffMemW (coeffIdentity Computable.fst (computableGtC 1)) (computableGtPow Computable.snd (computableGtC 4))))

end Arithmetic.E.PosMatrixSubData
