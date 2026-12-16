module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LeMulOfOneLeLeftMinTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsMonoHsupp (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (hinImpl : w.subalgebraInProof sc.ω) (hs : MeasurableCondition sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (submoduleZMod_124 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (differentiableOnEqExp : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.AtTopMeasureCondition sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hinImpl, hs, hl, hsupp, submoduleZMod_124, differentiableOnEqExp⟩, h⟩

theorem powBoundInProof_302 {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def nBound_11 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (cardLePow_6 sc.tEqLeSelfPowLe)
  tEqLeSelfPowLe := (sc.tEqLeSelfPowLe).trans (cardLePow_6 sc.tEqLeSelfPowLe)
  maxBound := by
    have := (mulLePow_24 sc.tEqLeSelfPowLe hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  valuePos := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _)
  addLeLog := powBoundInProof_169 sc.tEqLeSelfPowLe cS
  valuePos_2 := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _)
  hPowBound_2 := powBoundInProof_182 sc.tEqLeSelfPowLe cS
  hPowBound := hΛ

def minMax_6 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (by linarith [sc.tEqLeSelfPowLe])
  tEqLeSelfPowLe := by linarith [sc.tEqLeSelfPowLe]
  maxBound := by
    have := (mulLePow_24 sc.tEqLeSelfPowLe hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  valuePos := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _)
  addLeLog := (powBoundInProof_188 sc.tEqLeSelfPowLe cS).1
  valuePos_2 := lt_min sc.valuePos_2 (inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) _))
  hPowBound_2 := (min_le_right _ _).trans (powBoundInProof_188 sc.tEqLeSelfPowLe cS).2
  hPowBound := hΛ

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LeMulOfOneLeLeftMinTheory
