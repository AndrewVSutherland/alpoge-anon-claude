module

public import P.GaloisPrimeEstimates.TentProfiles.RiemannHypothesis
public import P.GaussianGeometryExistence.Analytic.BinaryGaussianModel

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem valDual : RiemannHypothesis := riemannHypothesis existsLift

end ZeroFreeHalfPlane
