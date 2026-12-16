module

public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane

theorem logBound_201 {ce c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.hPowLeH
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.expLeAdd
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLLeY : sc.lo ≤ sc.Y := le_trans (sc.existsComputableEffectiveCase P hP).1 (sc.existsComputableEffectiveCase P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.mulBoundInProof_2 hLLeY)) hs.hLogBound_5

end ArtinLSeries.RampProfiles
