module
public import P.EllipticGaloisImages.LargeImageFrames.FinrankFinrankPos

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement Corollaries NumberField Real Module

theorem hltFinrank : NumberFieldWeierstrassCurveCondition_61 := by
  intro wittVector_117 hquotInProof discrInProof_3 argumentInProof_2 hRootInProof_5 discrInProof_4 hNS A B monotoneInProof_95 hA hB F _ _ W p hΔ hValueNonneg_31 hp hlt
  by_contra hbig
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hFinrankEqLeSelfPow : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have gam_3 := (hA (finrank ℚ F)).1
  have hdA : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ hFinrankEqLeSelfPow
    omega
  have hFinrankIdentity_5 : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hd1Impl)
    omega
  obtain ⟨K, _, _, V, hK, hred⟩ :=
    wittVector_117 B hB F W p hΔ hValueNonneg_31 hp h5 (by omega) (by omega) hbig
  exact finrankFinrankPos_27 discrInProof_3 hquotInProof argumentInProof_2 hRootInProof_5 discrInProof_4 hNS monotoneInProof_95 hA hB V p (finrank ℚ F)
    hred hp hK hlt'

end Corollaries.LargeModPImage
