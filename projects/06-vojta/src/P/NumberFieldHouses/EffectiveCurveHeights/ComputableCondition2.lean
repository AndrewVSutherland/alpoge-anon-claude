import P.NumberFieldHouses.EffectiveCurveHeights.BlockSizeComputableCondition

namespace Arithmetic.D

theorem computableCondition_73 {B blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hE : BlockSizeComputableCondition_2) (cBImpl : Computable B)
    (isAdicCompleteSpan : Computable blockSizeImpl) (cc : Computable fun q : ℕ × ℕ × ℕ => continuousGtFderiv q.1 q.2.1 q.2.2) (hB : CardCondition_5 B)
    (hO : BlockSizeCardCondition blockSizeImpl) (hF : NumberFieldFinrankCondition_56 continuousGtFderiv) (hA : PrimeMvPolynomialCondition_2) (hP : PrimeWittVectorCondition_17) : ComputableCondition_14 :=
  ⟨MvPolynomialTotalDegreeCondition_5 B blockSizeImpl continuousGtFderiv, hE B blockSizeImpl continuousGtFderiv cBImpl isAdicCompleteSpan cc, blockSizeInProof_2 hB hO hF hA hP⟩

end Arithmetic.D
