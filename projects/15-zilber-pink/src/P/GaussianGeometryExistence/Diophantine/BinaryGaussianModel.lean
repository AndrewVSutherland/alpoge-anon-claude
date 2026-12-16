import P.AbcPolynomialMethod.GeneralPosition.KeyVal
import P.ResidueGeometry.PrimeErrorTerms.Matrix
import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound
import P.GaloisGaussianGeometry.BaseGeometryExistence.FoundationsLemmas

namespace Arithmetic.G
open ArithmeticProofFramework

theorem nonempty_binaryGaussianModel : HasBinaryGaussianModel :=
  let ⟨c⟩ := DyadicCycleBound.dyadicCycleLowerBound.nonempty_liouvilleFlatCertificate
  FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat c

theorem cardIdentity_88 (hD : DepSubmoduleCondition PrimePowerModules.matrixInProof_219) (hW : ArithmeticCondition_154 PrimePowerModules.matrixInProof_219)
    (hA : ArithmeticCondition_145 PrimePowerModules.matrixInProof_219) (hR : DepSmallCondition PrimePowerModules.matrixInProof_219) (hB : ValConditionCondition_2 PrimePowerModules.matrixInProof_219) : ComputableMonotoneCondition :=
  keyVal (fun R _ => matrixInProof_461 nonempty_binaryGaussianModel R) hD hW hA hR hB

end Arithmetic.G
