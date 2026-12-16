module
public import P.SzpiroConjecture.MinimalDiscriminants.QualitativeNaturalAbc
public import P.SzpiroConjecture.MinimalDiscriminants.GcdGcdPosOfNeZeroLeft
public import P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroMax
public import P.SzpiroConjecture.MinimalDiscriminants.AddPos
public import P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroOneLeIffNeZero
public import P.SzpiroConjecture.MinimalDiscriminants.DivLtIffMax
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationKey
public import P.SzpiroConjecture.MinimalDiscriminants.OnePosFindGreatest
public import P.SzpiroConjecture.MinimalDiscriminants.DivPosDivLtIff
public import P.SzpiroConjecture.MinimalDiscriminants.LeTransMax
public import P.SzpiroConjecture.MinimalDiscriminants.OnePosFiniteIcc
public import P.SzpiroConjecture.MinimalDiscriminants.OnePosFinrank

@[expose] public section

namespace Corollaries

theorem oneBoundAddPos : QualitativeNaturalAbcCondition_17 :=
  oneBound_148 gcdGcdPosOfNeZeroLeft subNeZeroMax addPos_6

theorem oneBound_152 : QualitativeNaturalAbcCondition_31 :=
  oneBound_236 gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero divLtIffMax

theorem oneBound_96 : QualitativeNaturalAbcCondition :=
  oneBound_172 gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero cRelationKey
    onePosFindGreatest divPosDivLtIff

theorem oneBound_451 : QualitativeNaturalAbcCondition_21 :=
  corollariesInProof_331 oneBound_96 leTransMax

theorem abcStatementQualitativeNaturalAbc : AbcStatement.QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_21 :=
  qualitativeNaturalAbc_15 oneBound_96 onePosFiniteIcc

end Corollaries
