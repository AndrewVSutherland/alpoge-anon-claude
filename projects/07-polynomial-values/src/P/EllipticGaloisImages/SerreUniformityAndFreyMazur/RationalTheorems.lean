import P.EllipticGaloisImages.SerreUniformityAndFreyMazur.RationalStatements
import P.SzpiroConjecture.MinimalDiscriminants.Arithmetic

open Arithmetic.SubTranscendentalCondition.ToBlocksCondition

theorem Arithmetic.SubTranscendentalCondition.ToBlocksCondition.serreAndFreyMazurRatAbove {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    SerreUniformityRatAbove (2 ^ 2 ^ l) ∧ FreyMazurRatAbove (2 ^ 2 ^ l) :=
  weierstrassCurvePrime hk hl

theorem serreUniformityRatAbove : SerreUniformityRatAbove (2 ^ 2 ^ 161) :=
  (serreAndFreyMazurRatAbove (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem freyMazurRatAbove : FreyMazurRatAbove (2 ^ 2 ^ 161) :=
  (serreAndFreyMazurRatAbove (k := 150) (l := 161) (by norm_num) (by norm_num)).2
