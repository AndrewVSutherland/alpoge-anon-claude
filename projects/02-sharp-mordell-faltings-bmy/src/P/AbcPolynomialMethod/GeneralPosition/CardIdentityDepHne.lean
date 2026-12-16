import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity
import P.AbcPolynomialMethod.GeneralPosition.DepEx
import P.AbcPolynomialMethod.GeneralPosition.DepDepth
import P.AbcPolynomialMethod.GeneralPosition.DepHalfPos
import P.AbcPolynomialMethod.GeneralPosition.DistCondition
import P.GaussianGeometryMethod.RandomIntegerVariables.MvPolynomialLeCard

namespace Arithmetic

theorem cardIdentityDepHne : ComputableMonotoneCondition :=
  G.cardIdentity_88 (G.depHne G.depDepIdentity) (G.dataInProof_8 _)
    (G.depHalfPos _) (G.depSmall _) (B.cardOneDivPos _)

end Arithmetic
