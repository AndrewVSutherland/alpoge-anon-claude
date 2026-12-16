module
public import P.SerreUniformityBounds.WeierstrassPFunction.CoeffNotNotEq
public import P.SerreUniformityBounds.WeierstrassPFunction.MvPolynomialEqZero
public import P.SerreUniformityBounds.WeierstrassPFunction.AEqZero
public import P.SerreUniformityBounds.WeierstrassPFunction.AnalyticAtEqDeriv
public import P.SerreUniformityBounds.WeierstrassPFunction.IsPrimitiveRootEqAnalyticAt

namespace Corollaries

public theorem corollariesInProof_357 : CorollariesCondition_470 :=
  fun _ hj _ _ _ hu h₁ h₂ ↦ coeffNotNotEq hj hu h₁ h₂

public theorem powerSeries_27 : AnalyticAtDerivCondition :=
  fun _ _ _ hψ h0 h1 hDerivEqMul ↦ powerSeries_20 hψ h0 h1 hDerivEqMul

public theorem corollariesInProof_460 : MvPolynomialAnalyticAtCondition :=
  fun _ _ _ hψ h ↦ mvPolynomialEqZero_27 hψ h

public theorem corollariesInProof_409 : MvPolynomialPrimeCondition_17 :=
  fun _ _ _ _ _ _ _ hp hdetImpl hA isSymmInProof_32 h ↦ aEqZero_13 hp hdetImpl hA isSymmInProof_32 h

public theorem corollariesInProof_436 : IsPrimitiveRootAnalyticAtCondition :=
  fun _ _ _ _ _ _ he hζ hg hg0 hg1 hR hR0Impl hM hM0Impl hMulBound_24 primeCondition_23 ↦
    analyticAtEqDeriv he hζ hg hg0 hg1 hR hR0Impl hM hM0Impl hMulBound_24 primeCondition_23

public theorem corollariesInProof_515 : PrimeIsPrimitiveRootCondition_3 :=
  fun _ _ _ hp hu ↦ isPrimitiveRootEqAnalyticAt hp hu

end Corollaries
