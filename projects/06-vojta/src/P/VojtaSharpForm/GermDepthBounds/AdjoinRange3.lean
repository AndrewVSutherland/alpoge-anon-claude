import P.BombieriLangHeights.ExplicitTowerBounds.ComputableCurvesFilter
import P.BombieriLangHeights.IdealSheafHeights.BirationalData
import P.VojtaSharpForm.GermDepthBounds.HboundLam
import P.VojtaSharpForm.GermDepthBounds.HPdimTHcard
import P.VojtaSharpForm.GermDepthBounds.LogNorm
import P.VojtaSharpForm.GermDepthBounds.DimTower
import P.VojtaSharpForm.GermDepthBounds.ErrErr
import P.VojtaSharpForm.GermDepthBounds.FormHeight

namespace Arithmetic.ErrSizeTheory
open Arithmetic.CompleteVarieties.IdealSheafHeights

theorem filterInProof_2 : BirationalData :=
  ⟨TowerFactorials.filterInProof_2, hboundLam, hPdimTHcard_2, hstrictErr, dimTower,
    errInProof_4, formHeightInProof_4⟩

theorem adjoinRange_8 : ArithmeticCondition_32 := (computableCurves filterInProof_2).1

theorem computableCurvesFilter_3 : ArithmeticCondition_60 towerInProof_4 := (computableCurves filterInProof_2).2

theorem adjoinRange_6 : NumberFieldIdealSheafDataCondition_3 ∧ NumberFieldIdealSheafDataCondition_5 := ⟨(atlasValueIdentity filterInProof_2).1, (atlasValueIdentity filterInProof_2).2.1⟩

end Arithmetic.ErrSizeTheory
