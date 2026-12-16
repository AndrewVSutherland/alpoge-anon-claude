module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Range
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

def zMod_9 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, -(u : ℚ); 0, 1]

end ZeroFreeHalfPlane
