module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane

structure IndepCondition (c : ℕ) (B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ) : Prop where
  tEqLeSelfPowLe : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  addLeLog : sc.e ≤ (sc.T ^ c)⁻¹
  hLe_13 : h⁻¹ ≤ sc.τ
  hMulBound_14 : 100 * sc.T * h⁻¹ ≤ sc.τ
  hPowLeH : sc.T ^ c ≤ h
  mulBoundInProof_2 : (h * sc.T) ^ c ≤ sc.lo
  hPowBound : (h * sc.T) ^ c ≤ sc.ω.Λ
  realInProof_7 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.ValFrameCondition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  powBoundInProof_17 : sc.Y ≤ 2 * sc.lo
  hLogBound_5 : Real.log sc.Y ≤ B * Real.log x
  hPowBound_5 : (h * sc.T) ^ c ≤ sc.G
  hPowBound_15 : sc.G ^ c ≤ sc.ω.Λ

structure IndepConditionNumberFieldIsGalois {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L)
    (c : ℕ) (B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ) : Prop extends IndepCondition c B x sc h where
  thinInProof : w.SubalgebraIdealCondition sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  algebraMapLeS : w.algebraMapInProof ^ 10 ≤ Real.log x


structure AddBoundThinThinData_2 (c : ℕ) (B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ) : Prop where
  tEqLeSelfPowLe : x ^ c ≤ sc.T
  addBound_6 : sc.n ≤ ⌈x⌉₊
  addLeLog : sc.e ≤ (sc.T ^ c)⁻¹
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

theorem IndepCondition.toD {c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : IndepCondition c B x sc h) : AddBoundThinThinData_2 c B x sc h :=
  ⟨hs.tEqLeSelfPowLe, hs.n_eq.le, hs.addLeLog, hs.hLe_13, hs.hPowLeH, hs.mulBoundInProof_2, hs.hPowBound, hs.realInProof_7, hs.thin, hs.powBoundInProof_17,
    hs.hLogBound_5, hs.hPowBound_5, hs.hPowBound_15⟩

theorem _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.logBound_637 (sc : UltrafilterTendstoAtTopRepData) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.hLogLeT
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.tEqLeSelfPowLe]

def _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.logBound_114 (sc : UltrafilterTendstoAtTopRepData) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : UltrafilterTendstoAtTopRepData :=
  { sc with n := m, nBound := h1, hLogLeT := sc.logBound_637 m hm }

theorem _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.oneDivLeOneDivOfLeLe_3 (sc : UltrafilterTendstoAtTopRepData) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.addLeLog.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.powBoundInProof_1124 (sc : UltrafilterTendstoAtTopRepData) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.valuePos
  have coefficientNormInProof : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le coefficientNormInProof h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.tEqLeSelfPowLe])
  exact sc.hPowBound_2.trans (pow_le_pow_left₀ h0 h 4)

def _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.evalIffShift (sc : UltrafilterTendstoAtTopRepData) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := h1
  tEqLeSelfPowLe := h2
  maxBound := h3.trans sc.maxBound
  valuePos := sc.valuePos
  addLeLog := ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.oneDivLeOneDivOfLeLe_3 sc T₁ h2 h3
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.powBoundInProof_1124 sc T₁ h2 h3
  hPowBound := sc.hPowBound

end ArtinLSeries
