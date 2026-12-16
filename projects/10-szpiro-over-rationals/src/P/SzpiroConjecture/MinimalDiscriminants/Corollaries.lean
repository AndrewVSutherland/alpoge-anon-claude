module
public import P.SzpiroConjecture.MinimalDiscriminants.LeOfDvdPosOfDvdOfPos
public import P.SzpiroConjecture.MinimalDiscriminants.Corollaries4

public section

namespace Corollaries

theorem corollariesInProof_209 (hdvd : WeierstrassCurveIsGloballyMinimal_10) (argumentInProof_118 : WeierstrassCurveIsGloballyMinimal_15) :
    NaturalInequalityAtWeierstrass_5 :=
  leOfDvdPosOfDvdOfPos hdvd argumentInProof_118

theorem corollariesInProof_242 (hdvd : WeierstrassCurveIsGloballyMinimal_10) (argumentInProof_7 : WeierstrassCurveIsGloballyMinimal_12) :
    NaturalInequalityAtWeierstrass_4 :=
  corollariesInProof_276 hdvd argumentInProof_7

end Corollaries
