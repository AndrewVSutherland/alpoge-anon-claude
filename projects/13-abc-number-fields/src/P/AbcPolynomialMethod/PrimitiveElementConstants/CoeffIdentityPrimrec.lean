import P.AbcPolynomialMethod.PrimitiveElementConstants.PrimcodableComputableCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic Arithmetic.modularFormCard

theorem primrecUnpaired : PrimrecCondition := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem coeffIdentityPrimrec : PrimcodableComputableCondition := fun _ _ _ _ hf hg =>
  ⟨coeffIdentity hf hg, coeffMemW hf hg, computableGtPow hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

end Arithmetic.E.PosMatrixSubData
