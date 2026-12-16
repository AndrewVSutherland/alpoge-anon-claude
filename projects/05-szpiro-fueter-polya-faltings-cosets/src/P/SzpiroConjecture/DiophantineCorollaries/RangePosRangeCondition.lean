module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition2
public import P.SzpiroConjecture.DiophantineCorollaries.HcoverHeightOneSpectrum
public import P.SzpiroConjecture.DiophantineCorollaries.FiniteDimensionalOfRestrictScalars

@[expose] public section

namespace Corollaries

open AbcStatement

theorem rangeCondition_3 (hN : CorollariesCondition_216) (hG : RangeCondition_13) :
    RangeCondition_12 :=
  hG _ hN

theorem rangePos_3 (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < rangeInProof_21 B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem rangePosRangeCondition_2 (hN : CorollariesCondition_216) (hG : RangeCondition_13)
    (hF : RelativeInequalityAtRangeCondition_3) (hD : CorollariesCondition_126) :
    RelativeInequalityAtRangeCondition_2 := fun A C hA hC ↦
  hD _ finiteDimensionalOfRestrictScalars_3 (hF A C _ (rangePos_3 _) hcoverHeightOneSpectrum hC
    (rangeCondition_3 hN hG) hA)

theorem rangePosRangeCondition (hN : CorollariesCondition_216) (hG : RangeCondition_13)
    (hF : RelativeInequalityAtRangeCondition_3) (hD : CorollariesCondition_97) : RelativeInequalityAtRangeCondition :=
  fun A C hA hC ↦ hD _ (hF A C _ (rangePos_3 _) hcoverHeightOneSpectrum hC
    (rangeCondition_3 hN hG) hA)

end Corollaries
