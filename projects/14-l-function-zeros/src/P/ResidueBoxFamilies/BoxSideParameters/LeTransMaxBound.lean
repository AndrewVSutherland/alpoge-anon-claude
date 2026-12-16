module

public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PostCarrier

open ZeroFreeHalfPlane

theorem leTransMaxBound {ce c c' : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c' B x sc h) : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.maxBound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.tEqLeSelfPowLe, hs.addBound_6, hs.hLe_13, (pow_le_pow_right₀ hT hc).trans hs.hPowLeH,
    (pow_le_pow_right₀ hhT hc).trans hs.mulBoundInProof_2, (pow_le_pow_right₀ hhT hc).trans hs.hPowBound, hs.realInProof_7, ?_, hs.powBoundInProof_17,
    hs.hLogBound_5, (pow_le_pow_right₀ hhT hc).trans hs.hPowBound_5, (pow_le_pow_right₀ hG hc).trans hs.hPowBound_15, hs.fderivEqElim, hs.hMulBound_3⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ArtinLSeries.CutOutInWeightImpl.PostCarrier
