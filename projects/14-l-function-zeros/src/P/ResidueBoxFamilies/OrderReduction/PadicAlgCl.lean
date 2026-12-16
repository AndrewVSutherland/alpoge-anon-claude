module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane

structure padicAlgCl (c : ℕ) (Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (M : ℕ) : Prop where
  subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc
  addLeLog : sc.e ≤ (sc.T ^ c)⁻¹
  hLe_13 : h⁻¹ ≤ sc.τ
  mulBoundInProof_2 : (h * sc.T) ^ c ≤ sc.lo
  hPowBound : (h * sc.T) ^ c ≤ sc.ω.Λ
  realInProof_7 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.ValFrameCondition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  powBoundInProof_17 : sc.Y ≤ 2 * sc.lo
  hPowBound_5 : (h * sc.T) ^ c ≤ sc.G
  hPowBound_10 : Θ ^ c ≤ sc.T
  maxBound : sc.T ^ c ≤ h
  hCardLePow : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ Θ ^ (-(c : ℝ))
  logBound_22 : Real.log sc.T ≤ Θ
  hLogBound_13 : Real.log sc.Y ≤ Θ
  hLogBound_7 : sc.n * Real.log sc.Y ≤ Θ
  hPowBound_8 : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  hPowBound_16 : sc.G ^ c ≤ sc.ω.Λ

end ArtinLSeries.BoxShearEstimates
