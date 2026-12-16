module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe
public import P.GaloisPrimeEstimates.TowerConstants.PowBound2
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def AlgebraMapCondition_7 (κ : ℕ) (ω : TotalDegreeRegularCondition) (g : TendstoFinsetSumCondition) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  MGeLogTopLeData κ ω g Lp m h k Y ℓ S G wd ∧ w.SubalgebraIdealCondition ω Y (S ^ κ)⁻¹ ∧ w.algebraMapInProof ≤ ℓ

variable {w} {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem powBoundInProof_64 (hR : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.hLe_8]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.hLe_18] : κ ≠ 0)
    linarith [hC.hPowLeM, hC.hLe_8]
  have h10Impl : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.hLe_18])
  exact ⟨hℓ, hm1, h10Impl.trans hC.hPowLeS⟩

private theorem algebraMapBound_11 (hR : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.algebraMapInProof := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem AlgebraMapCondition_7.powBoundAlgebraMap (hR : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) : w.UltrafilterFilterAtTopUniformOnData ω S G := by
  obtain ⟨hℓ, -, h10Impl⟩ := powBoundInProof_64 hR
  have hc := algebraMapBound_11 hR
  refine ⟨hR.1.powBoundAlgebraMap, hR.2.1.subalgebraInProof_10, ?_⟩
  have : w.algebraMapInProof ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem AlgebraMapCondition_7.mono {κ' : ℕ} (hR : w.AlgebraMapCondition_7 κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.powBoundAlgebraMap.1
  refine ⟨hR.1.mono hκ hκκ', PairMemDomUpperData.SubalgebraIdealCondition.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem AlgebraMapCondition_7.powLeQ (hR : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : LogCondition κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.MatrixPosCardBitsData ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, h8Impl⟩ := MGeRevPermApplyTheory.powLeQ hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, h8Impl⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem AlgebraMapCondition_7.cardLeOne (hR : w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, h10Impl⟩ := powBoundInProof_64 hR
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith [hR.1.hLe_8]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.cardLeAlgebraMap.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hValueNonneg_25 hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
