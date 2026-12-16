module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoGtNatAbs
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RealValuedLattice

theorem filterTendstoConstNhdsEq {L L' : Type} [CompleteRankLattice L] [CompleteRankLattice L'] {x : L2Filtration L} {y : L2Filtration L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.rankMeasure = y.rankMeasure :=
  L2Filtration.leAntisymmStepBoundEq (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end ZeroFreeHalfPlane
