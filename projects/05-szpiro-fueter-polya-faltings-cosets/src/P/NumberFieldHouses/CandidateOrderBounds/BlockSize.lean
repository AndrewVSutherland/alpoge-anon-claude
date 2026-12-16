import P.NumberFieldHouses.CandidateOrderBounds.BlockSizeBoundSize
import P.NumberFieldHouses.BinaryFormHouses.Arithmetic3
import P.NumberFieldHouses.WeightedWittVectors.Arithmetic2
import P.NumberFieldHouses.CandidateOrderBounds.HfdefWittVector
import P.NumberFieldHouses.CandidateOrderBounds.ValueNonneg
import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrderUnfold
import P.NumberFieldHouses.CandidateOrderBounds.HdUnfold
import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrderUnfold2
import P.NumberFieldHouses.CandidateOrderBounds.System
import P.NumberFieldHouses.CandidateOrderBounds.XPowEqMonomial
import P.NumberFieldHouses.CandidateOrderBounds.HformHconst
import P.NumberFieldHouses.CandidateOrderBounds.PrimePrimeIffPrimeInt
import P.NumberFieldHouses.CandidateOrderBounds.MapProdMapPow

namespace Arithmetic.BinaryForms

theorem linearIndependentIdentity : MaxCandidateOrderCondition :=
  valueNonneg_273 maxCandidateOrderUnfold_2 hdUnfold maxCandidateOrderUnfold systemInProof valueNonnegMatrix_2 hformHconst_2 primePrimeIffPrimeInt_2 mapProdMapPow

theorem blockSizeInProof_10 {B blockSizeImpl memSupportIffCoeffSum kf : ℕ → ℕ} {s q : ℕ} (hB : CardCondition_5 B) (hO : BlockSizeCardCondition blockSizeImpl)
    (hc : IhCasesCondition q s memSupportIffCoeffSum kf) (hq : 3 ≤ q) (d t : ℕ) :
    NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (blockSizeBoundSize arithmeticInProof_8 B blockSizeImpl s memSupportIffCoeffSum kf d q t) :=
  blockSizeInProof_5 linearIndependentIdentity arithmeticInProof_48 WittVectorWeights.arithmeticInProof_39 hfdefWittVector maxCandidateOrderUnfold hB hO hc hq d t

end Arithmetic.BinaryForms
