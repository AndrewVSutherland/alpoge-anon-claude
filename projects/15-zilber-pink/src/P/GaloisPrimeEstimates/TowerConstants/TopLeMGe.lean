module
public import P.GaloisPrimeEstimates.TowerConstants.TowerConstants
public import P.GaloisPrimeEstimates.TentProfiles.LamNeZeroCondition
public import P.GaloisPrimeEstimates.DepthMeasures.MemIccIcc
public import P.GaloisPrimeEstimates.DepthMeasures.InlStrictBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ZeroFreeHalfPlane.DepTauCardDepData

structure MGeLogTopLeData (κ : ℕ) (ω : TotalDegreeRegularCondition) (g : TendstoFinsetSumCondition) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  powBoundAlgebraMap : UltrafilterFilterAtTopUniformOnData ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  hLe_8 : 200 ≤ ℓ
  hPowLeM : (200 * ℓ) ^ κ ≤ m
  hLe_18 : 10 ≤ κ
  hPowLeS : (m : ℝ) ^ (40 * κ) ≤ S
  hLogBound_9 : Real.log S ≤ ℓ
  hLogBound_10 : Real.log G ≤ ℓ
  hLogLePow : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.ValFrameCondition Y (S ^ κ)⁻¹
  hPowLeY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  hPowBound_24 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  hPowLeG_2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  hExpBound : (S * g.expInProof_11 L) ^ κ ≤ g.β
  powLeCur : S ^ κ ≤ k
  hMulLeExp : 2 * (m * wd) ≤ k * g.expInProof_8 L
  hPowLeExp : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.expInProof_11 L
  hPowLeExp_2 : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.expInProof_11 L * g.expInProof_8 L
  hPowBound_31 : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  hLe_7 : g.expInProof_8 L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  hLe_3 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  rBound_4 : (m : ℝ) ^ 6 ≤ 2 ^ h
  powBoundInProof_5 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  valuePos_8 : 1 ≤ L

theorem MGeLogTopLeData.mono {κ κ' : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MGeLogTopLeData κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    MGeLogTopLeData κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.hPowLeS
  have hpr : (1 : ℝ) ≤ g.expInProof_11 L := by
    unfold TendstoFinsetSumCondition.expInProof_11
    exact Real.one_le_exp (by have := g.hValuePos_2; positivity)
  have hk1Impl : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.powLeCur
  have hAddBound_15 : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.hExpBound
  have hj1 : (1 : ℝ) ≤ g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8
    exact one_le_mul_of_one_le_of_one_le hAddBound_15 hpr
  have hOneLeWd : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.hLe_7
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeWd
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.hLe_8]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have hSPos : 0 < S ^ κ := by positivity
  have consValFinOne := hR.thin
  unfold TotalDegreeRegularCondition.ValFrameCondition at consValFinOne
  refine
    { powBoundAlgebraMap := hR.powBoundAlgebraMap
      m_ge := hR.m_ge
      hLe_8 := hR.hLe_8
      hPowLeM := (pow_le_pow_right₀ hℓ hκκ').trans hR.hPowLeM
      hLe_18 := hκ
      hPowLeS := (pow_le_pow_right₀ hm1 (by omega)).trans hR.hPowLeS
      hLogBound_9 := hR.hLogBound_9
      hLogBound_10 := hR.hLogBound_10
      hLogLePow := hR.hLogLePow
      thin := ?_
      hPowLeY := (pow_le_pow_right₀ hb1 hκκ').trans hR.hPowLeY
      hPowBound_24 := (pow_le_pow_right₀ hb1 hκκ').trans hR.hPowBound_24
      hPowLeG_2 := hR.hPowLeG_2
      hExpBound := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.hExpBound
      powLeCur := hsk.trans hR.powLeCur
      hMulLeExp := hR.hMulLeExp
      hPowLeExp := hR.hPowLeExp
      hPowLeExp_2 := hR.hPowLeExp_2
      hPowBound_31 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hk1Impl hS1) hκκ') (by positivity)).trans
        hR.hPowBound_31
      hLe_7 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.hLe_7
      top_le := hR.top_le
      hLe_3 := hR.hLe_3
      rBound_4 := hR.rBound_4
      powBoundInProof_5 := hR.powBoundInProof_5
      valuePos_8 := hR.valuePos_8 }
  unfold TotalDegreeRegularCondition.ValFrameCondition
  intro P hP
  obtain ⟨h1, h2⟩ := consValFinOne P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def LogCondition (κ : ℕ) (ω : TotalDegreeRegularCondition) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def topLe_2 (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  memIcc_3 B * memIcc (mGe m) * r * wd / (2 * B)

def iccLog (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (mGe m), Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) * memIcc_3 B *
    MaxLeMaxAntitoneTheory.pairIdentity_3 (minLam k (topLe_2 m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (inlStrictBound B) i

end ZeroFreeHalfPlane
