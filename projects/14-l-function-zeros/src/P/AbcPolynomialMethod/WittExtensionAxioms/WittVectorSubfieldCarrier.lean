module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import Mathlib.RingTheory.WittVector.Basic

@[expose] public section

namespace ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework

abbrev WittVectorSubfieldCarrier (p : ℕ) [Fact p.Prime] : Type := WittVector p (ResidueGeometry.PrimeFieldClosure p)

end ArtinLSeries.WittLinearExtension
