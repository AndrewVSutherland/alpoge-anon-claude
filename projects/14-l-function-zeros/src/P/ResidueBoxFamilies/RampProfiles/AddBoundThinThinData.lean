module
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane

structure AddBoundThinThinData (ce c : ℕ) (B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ) : Prop where
  tEqLeSelfPowLe : x ^ c ≤ sc.T
  addBound_6 : sc.n ≤ ⌈x⌉₊
  hLe_13 : h⁻¹ ≤ sc.τ
  hPowLeH : sc.T ^ c ≤ h
  mulBoundInProof_2 : (h * sc.T) ^ c ≤ sc.lo
  hPowBound : (h * sc.T) ^ c ≤ sc.ω.Λ
  realInProof_7 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.ValFrameCondition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  powBoundInProof_17 : sc.Y ≤ 2 * sc.lo
  hLogBound_5 : Real.log sc.Y ≤ B * Real.log x
  hPowBound_5 : (h * sc.T) ^ c ≤ sc.G
  hPowBound_15 : sc.G ^ c ≤ sc.ω.Λ
  fderivEqElim : sc.e = (sc.T ^ ce)⁻¹
  hMulBound_3 : sc.T * h⁻¹ ≤ sc.τ

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
