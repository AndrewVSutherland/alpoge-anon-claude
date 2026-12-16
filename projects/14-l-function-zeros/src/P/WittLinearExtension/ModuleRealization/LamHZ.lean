module

public import P.WittLinearExtension.ModuleRealization.LinesLam
public import P.WittLinearExtension.ModuleRealization.LamSubmoduleSubfield
public import P.WittLinearExtension.ModuleRealization.ComapBoundTor
public import P.WittLinearExtension.ModuleRealization.LamGamIdentity
public import P.WittLinearExtension.ModuleRealization.NamesEmbedding
public import P.WittLinearExtension.ModuleRealization.LamKey
public import P.WittLinearExtension.ModuleRealization.Subgroup
public import P.WittLinearExtension.ModuleRealization.LamMeasurableSet
public import P.WittLinearExtension.ModuleRealization.LamUnfold
public import P.WittLinearExtension.ModuleRealization.LamLine
public import P.WittLinearExtension.ModuleRealization.LamHZ2
public import P.WittLinearExtension.ModuleRealization.SpecMove
public import P.WittLinearExtension.ModuleRealization.LamSpan
public import P.WittLinearExtension.ModuleRealization.MoveLam
public import P.WittLinearExtension.ModuleRealization.ZModIdeal
public import P.WittLinearExtension.ModuleRealization.MoveComapBound

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension

theorem lamHZ : LamCondition_4 :=
  linesLam lamGamIdentity namesEmbedding lamKey lamUnfold lamLine lamHZ_2 zModCIdentity specMove lamSpan
    moveLam zModIdeal lamMeasurableSet moveComapBound lamSubmoduleSubfield comapBoundTor

end ArtinLSeries.WittLinearExtension.ModuleRealization
