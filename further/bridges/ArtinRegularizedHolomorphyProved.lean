import Statements.ArtinRegularizedHolomorphy
import P.ArtinLFunctions.ArtinHolomorphy.RegularizedArtinHolomorphy

namespace ArtinRegularizedHolomorphyProof

theorem inertiaInvariants_agree :
    @ArtinRegularizedHolomorphy.inertiaInvariants = @ArtinLSeries.inertiaInvariants := rfl

theorem isFrobeniusAt_agree :
    @ArtinRegularizedHolomorphy.IsFrobeniusAt = @ArtinLSeries.IsFrobeniusAt := rfl

theorem isEulerFactor_agree :
    @ArtinRegularizedHolomorphy.IsEulerFactor = @ArtinLSeries.IsEulerFactor := rfl

theorem regularizedHolomorphy_agree :
    @ArtinRegularizedHolomorphy.RegularizedHolomorphy = @ArtinLSeries.RegularizedHolomorphy := rfl

theorem regularizedArtinHolomorphy_agree :
    ArtinRegularizedHolomorphy.RegularizedArtinHolomorphy = ArtinLSeries.RegularizedArtinHolomorphy := rfl

theorem theoremProved : ArtinRegularizedHolomorphy.Statement :=
  regularizedArtinHolomorphy_agree.mpr ArtinLSeries.Unconditional.regularizedArtinHolomorphy

end ArtinRegularizedHolomorphyProof
