import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial
import P.SmallPlaneModels.PlaneModelReduction.NormIdentity

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

theorem mvPolynomialEqFinrankBound (L : Type) [Field L] [Algebra F L] {G : (subringInProof_4 F)[X]} (hG : G.Monic) (H : (subringInProof_4 F)[X]) :
    MvPolynomial.map (algebraMap F L) (finrankBound G H) = finrankBound (lift L G) (lift L H) :=
  normIdentity_4 (MvPolynomial.map (algebraMap F L)) hG H

end ExplicitBounds.CurveHeights.SmoothEtaleChart
