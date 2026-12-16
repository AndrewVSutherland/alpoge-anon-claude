module

public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.PrimeSubgroupCondition
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.ZModNeTrace

@[expose] public section

namespace Corollaries

theorem corollariesInProof_90 : PrimeSubgroupCondition_2 :=
  fun p _ G ↦ zModNeTrace p G

end Corollaries
