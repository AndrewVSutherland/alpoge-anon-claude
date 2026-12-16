import P.NumberFieldHouses.IdealNormBounds.TowerCondition
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic.modularFormCard

def ComputableLamIdentityCondition : Prop :=
  PrimrecCondition → PrimcodableComputableCondition → ∀ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum → Computable kf →
    Computable₂ fun d t => powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t))

def ComputableMatrixCondition_7 : Prop :=
  PrimrecCondition → PrimcodableComputableCondition → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => matrixInProof_63 cF d t (J d t) (Q d t)

def ComputableBlockSizeCondition : Prop := PrimrecCondition → PrimcodableComputableCondition → Computable blockSize

def ComputableConstantTupleCondition : Prop := PrimrecCondition → PrimcodableComputableCondition → Computable ConstantTuple.constantSizeC

def ComputableArithmeticCondition : Prop := PrimrecCondition → PrimcodableComputableCondition → Computable₂ Arithmetic.F.arithmeticInProof_18

end Arithmetic.E.PosMatrixSubData
