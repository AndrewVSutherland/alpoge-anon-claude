import P.VojtaSharpForm.JacobianHeightDescent.HGGIndepHspanHsize
import P.ArithmeticVariants.SharpInequalityAssembly.PowGt
import P.EffectiveVojtaInequality.SizeCalculusRules.MvPolynomialAeval
import P.VojtaSharpForm.TangentSpaceHeights.SizeSizeBound
import P.VojtaSharpForm.TangentSpaceHeights.HbasicAlgebraicIndependent
import P.VojtaSharpForm.TangentSpaceHeights.ElimInr
import P.VojtaSharpForm.TangentSpaceHeights.CardElim
import P.VojtaSharpForm.TangentSpaceHeights.HstepHadmissible
import P.VojtaSharpForm.TangentSpaceHeights.ExpOneLeExp
import P.VojtaSharpForm.TangentSpaceHeights.UnfoldFinrank
import P.VojtaSharpForm.TangentSpaceHeights.Subalgebra
import P.VojtaSharpForm.TangentSpaceHeights.HzHspan
import P.VojtaSharpForm.TangentSpaceHeights.DsimpCoord
import P.VojtaSharpForm.TangentSpaceHeights.Chart
import P.VojtaSharpForm.TangentSpaceHeights.HcardCard

namespace Arithmetic.V.SharpForm
open Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.Variants.Toolkit

theorem rankHstepHadmissible (a : ℕ) : NumberFieldFinrankCondition_216 a (arithmeticInProof a)^[9 ^ 5] :=
  have rank := PolynomialElimination.boundedDegreeMvPolynomial_14
    (PolynomialElimination.hlocNoethHzero PolynomialElimination.existsEquivFinRange PolynomialElimination.systemInProof)
  have explicitConstantsForm := arithmeticVariants_11 a _ _ (bGtPowLePowRight (i := 0) (j := 4) arithmeticInProof_17)
  hstepHadmissible arithmeticInProof_17 (PolynomialElimination.oneBoundBoundedDegree rank) (ParameterDependence.AlgebraicClosureTotalDegreePowTheory.arithmeticLiftCondition rank) a _ _
    (bGtPowLePowRight (i := 4) (j := 5) arithmeticInProof_17)
    (arithmeticVariants_14 (DerivationCharZeroTheory.dualLoc DerivationCharZeroTheory.mvPolynomialAeval DerivationCharZeroTheory.hunitNotLt DerivationCharZeroTheory.finiteDimensionalIffFg
      DerivationCharZeroTheory.injectiveAeval) DerivationCharZeroTheory.mvPolynomialAeval DerivationCharZeroTheory.intermediateFieldAdjoin a _ _ (bGtPowLePowRight (i := 1) arithmeticInProof_17)
      (hstepDen PolynomialElimination.existsEquivFinRange SizeCalculus.mvPolynomialAeval_7 a _ _ (bGtPowLePowRight (i := 0) arithmeticInProof_17)))
    explicitConstantsForm.1 explicitConstantsForm.2

theorem parametersReg : NumberFieldMvPolynomialCondition_6 :=
  have parameters := sizeSizeBound hGGIndepHspanHsize.reg
  hcardCard_2 arithmeticInProof_17 hGGIndepHspanHsize.reg (fIdentityHstrict hGGIndepHspanHsize.reg hGGIndepHspanHsize.extension hGGIndepHspanHsize.above)
    (hbasicAlgebraicIndependent arithmeticInProof_17 (generatorBGt (UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17)) hGGIndepHspanHsize.reg hGGIndepHspanHsize.dependent parameters)
    (hcoordRegularIdentity ParameterDependence.hWKey hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear parameters) cardElim_3 rankHstepHadmissible
    (hzHspan expOneLeExp_2 unfoldFinrank_3 phaseInProof_7) dsimpCoord

end Arithmetic.V.SharpForm
