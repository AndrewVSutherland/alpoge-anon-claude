module
public import P.ThetaNullHeights.SymmetricForms.Neron2
public import P.ThetaNullHeights.SymmetricForms.SpecialisesInl
public import P.ThetaNullHeights.SymmetricForms.ConjIdentity
public import P.ThetaNullHeights.SymmetricForms.HaveIPolynomial
public import P.ThetaNullHeights.SymmetricForms.SubmoduleMatrixHgs

@[expose] public section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem subInProof_40 : LiftCondition :=
  LiftCondition.neron LiftCondition.specialisesInl LiftCondition.conjIdentity_16 LiftCondition.haveIPolynomial LiftCondition.submoduleMatrixHgs

end Arithmetic.AbelianHeights.ThetaNullHeight
