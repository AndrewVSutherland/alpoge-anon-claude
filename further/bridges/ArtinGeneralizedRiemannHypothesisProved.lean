import Statements.ArtinGeneralizedRiemannHypothesis
import P.ArtinLFunctions.ArtinHolomorphy.RegularizedArtinHolomorphy

namespace ArtinGeneralizedRiemannHypothesisProof

theorem inertiaInvariants_agree :
    @ArtinGeneralizedRiemannHypothesis.inertiaInvariants = @ArtinLSeries.inertiaInvariants := rfl

theorem isFrobeniusAt_agree :
    @ArtinGeneralizedRiemannHypothesis.IsFrobeniusAt = @ArtinLSeries.IsFrobeniusAt := rfl

theorem isEulerFactor_agree :
    @ArtinGeneralizedRiemannHypothesis.IsEulerFactor = @ArtinLSeries.IsEulerFactor := rfl

theorem regularizedArtinGRH_agree :
    ArtinGeneralizedRiemannHypothesis.RegularizedArtinGRH = ArtinLSeries.RegularizedArtinGRH := rfl

theorem theoremProved : ArtinGeneralizedRiemannHypothesis.Statement :=
  regularizedArtinGRH_agree.mpr ArtinLSeries.Unconditional.regularizedArtinGRH

end ArtinGeneralizedRiemannHypothesisProof
