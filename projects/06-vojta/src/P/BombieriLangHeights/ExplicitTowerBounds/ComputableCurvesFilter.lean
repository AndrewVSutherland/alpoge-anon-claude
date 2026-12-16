import P.BombieriLangHeights.ExplicitTowerBounds.SchemeSetting
import P.BombieriLangHeights.DivisorialModels.TowerGt
import P.BombieriLangHeights.ExplicitTowerBounds.HcardToFinset
import P.BombieriLangHeights.ExplicitTowerBounds.MatrixDetUnfold
import P.BombieriLangHeights.ExplicitTowerBounds.HspanHz
import P.BombieriLangHeights.ExplicitTowerBounds.DualHmonic
import P.BombieriLangHeights.ExplicitTowerBounds.HspanHstar
import P.BombieriLangHeights.ExplicitTowerBounds.HcomapEqHspan
import P.BombieriLangHeights.ExplicitTowerBounds.LiftCondition
import P.BombieriLangHeights.ExplicitTowerBounds.HstepAlgebraicIndependent
import P.BombieriLangHeights.ExplicitTowerBounds.HstepPowBound
import P.BombieriLangHeights.ExplicitTowerBounds.HGSubalgebra
import P.BombieriLangHeights.IdealSheafHeights.LiftMulIdentity
import P.BombieriLangHeights.DivisorialModels.KeyMatrixDet2
import P.BombieriLangHeights.ExplicitTowerBounds.HclosureLaw
import P.BombieriLangHeights.ExplicitTowerBounds.HgoodProper
import P.BombieriLangHeights.ExplicitTowerBounds.LiftCondition2
import P.BombieriLangHeights.ExplicitTowerBounds.PowBoundHg
import P.BombieriLangHeights.ExplicitTowerBounds.LeTransAddMem
import P.BombieriLangHeights.ExplicitTowerBounds.SuccLaw
import P.BombieriLangHeights.ExplicitTowerBounds.ErrLogNonneg
import P.BombieriLangHeights.ExplicitTowerBounds.ErrDual
import P.BombieriLangHeights.ExplicitTowerBounds.MvPolynomialCard
import P.BombieriLangHeights.ExplicitTowerBounds.LangCondition
import P.EffectiveVojtaInequality.SizeArithmetic.LangCondition
import P.BombieriLangHeights.ExplicitTowerBounds.PowBoundMonotone
import P.BombieriLangHeights.ExplicitTowerBounds.SizeDepth
import P.BombieriLangHeights.ExplicitTowerBounds.TowerZeroLe
import P.BombieriLangHeights.ExplicitTowerBounds.HqDivAddDiv
import P.BombieriLangHeights.ExplicitTowerBounds.IdealIdentity
import P.BombieriLangHeights.ExplicitTowerBounds.TowerFactorialUnfold
import P.BombieriLangHeights.ExplicitTowerBounds.TowerUnfold

namespace Arithmetic.TowerFactorials
open Arithmetic.V

theorem filterInProof_2 : BirationalData :=
  ⟨hcardToFinset_2, matrixDetUnfold, hspanHz, dualHmonic, hspanHstar, hcomapEqHspan,
    liftCondition_43, hstepAlgebraicIndependent, hstepPowBound_2, hGSubalgebra, liftMulIdentity,
    keyMatrixDet, hclosureLaw, hgoodProper, liftCondition_50, powBoundHg,
    leTransAddMem, succLaw, errLogNonneg, errDual, errHlowerEq, langCondition_17,
    langCondition_12, powBoundMonotone, sizeDepth_3, towerZeroLe, valuationIdentityAeval_2,
    hPdimTErr, towerFactorialUnfold, towerUnfold⟩

theorem computableCurvesFilter : TowerCondition_2 := (computableCurves compactnessRegSpecialise filterInProof_2 towerGt_2).1

theorem computableCurvesFilter_2 : TowerCondition_3 := (computableCurves compactnessRegSpecialise filterInProof_2 towerGt_2).2.1

theorem computableCurvesFilter_4 : TowerCondition_4 := (computableCurves compactnessRegSpecialise filterInProof_2 towerGt_2).2.2

end Arithmetic.TowerFactorials
