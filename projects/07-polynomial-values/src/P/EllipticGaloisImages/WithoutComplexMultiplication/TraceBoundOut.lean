module

public import P.EllipticGaloisImages.QExpansionPrinciple.PrimeMatrixCondition
public import P.EllipticGaloisImages.WithoutComplexMultiplication.ExistsMatrixNullCondition
public import P.EllipticGaloisImages.WithoutComplexMultiplication.TraceBound

@[expose] public section

namespace Corollaries

theorem outInProof_2 : PrimeMatrixCondition_4 := by
  intro p hp l hlpImpl A₁ A₂ hA₁ hA₂ hs₁ hs₂ τ₁ τ₂ hτ₁ hτ₂ ψ hψ hpEq
  exact NcardVolumeCondition.existsMatrixNullCondition_2 hp.out hlpImpl hA₁ hA₂ hs₁ hs₂ hτ₁ hτ₂ hψ hpEq

theorem traceBoundOut : PrimeMatrixCondition_5 := by
  intro p hp l _ A hA hs τ hτ J c hJImpl hc dependsOnInProof_17 a
  exact NcardVolumeCondition.traceBound_3 hp.out hA hs hτ hJImpl hc dependsOnInProof_17 a

end Corollaries
