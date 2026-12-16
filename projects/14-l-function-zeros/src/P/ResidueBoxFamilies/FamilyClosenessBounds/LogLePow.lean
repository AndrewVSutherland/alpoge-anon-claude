module

public import P.ResidueBoxFamilies.RampProfiles.FamZMod
import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound8
import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound
import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtLeSqrtSqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem distDistNonnegEq {f g Θ : w.A.M.F} (h : conePairing f (g ⊞₂ Θ) ≤ conePairing f g + conePairing f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := LeSqrtPowLePowIffLeftTheory.distLeMatrix_15 f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem distBound_256 {X : Type} [MetricSpace X] [IsCompleteCAT0 X] (a b : X) :
    dist (IsCompleteCAT0.mid a b) a ≤ dist a b / 2 ∧ dist (IsCompleteCAT0.mid a b) b ≤ dist a b / 2 := by
  have h1 := IsCompleteCAT0.distBound_20 a b a
  have h2 := IsCompleteCAT0.distBound_20 a b b
  rw [dist_self, dist_comm a (IsCompleteCAT0.mid a b)] at h1
  rw [dist_self, dist_comm b (IsCompleteCAT0.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := IsCompleteCAT0.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := IsCompleteCAT0.mid a b) (y := b)]

theorem distBound_246 {X : Type} [MetricSpace X] [IsCompleteCAT0 X] {a b b' m MatrixAevalIffCondition : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (IsCompleteCAT0.mid a b) a)
    (hb : dist m MatrixAevalIffCondition ≤ dist (IsCompleteCAT0.mid a b) b) (hBaseMembership : dist MatrixAevalIffCondition b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (IsCompleteCAT0.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, prodEqMul⟩ := distBound_256 a b
  have charZeroSubEqZero : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m MatrixAevalIffCondition b').trans (by linarith [hb.trans prodEqMul])
  have hc := IsCompleteCAT0.distBound_20 a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have mulBoundInProof : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have constantCoeffEqAdd : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem logLePow_12 (hT : TendstoNhdsCondition sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (hd0Impl : 0 ≤ d) :
    √((2 * (√s * oneInProof sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * oneInProof sc 2) + 2 * √(6 * s / sc.T))) ≤
      oneInProof sc 3 * √s := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have logInProof_164 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with hTdef
  have e2 : oneInProof sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have e3Impl : oneInProof sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, e3Impl]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with hE2Impl
  set E3 := T ^ (-((1 / 3 : ℝ) ^ 3)) with hMap_3
  set t := T ^ (1 / 1000 : ℝ) with ht
  have hRpowPosOfPosIdentity_4 : 0 < E2 := Real.rpow_pos_of_pos hT0Impl _
  have hSizeMaxEqBoxGt : 0 < E3 := Real.rpow_pos_of_pos hT0Impl _
  have hRpowLeOneOfOneLeOfNonposIdentity_2 : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have ht1Impl : 1 ≤ t := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hSqrtEqMulSelfSqrt : √T * √T = T := Real.mul_self_sqrt hT0Impl.le
  have hSqrtEqSqrtPos : 0 < √T := Real.sqrt_pos.2 hT0Impl
  have pointsInProof_13 : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := logInProof_164
  have hByIdentity_527 : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt pointsInProof_13
  have hExpBound_9 : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg hT0Impl.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hPowEqBy_222 : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [hExpBound_9, div_le_div_iff₀ hT0Impl hSqrtEqSqrtPos]
    nlinarith
  have hPowIdentity_552 : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [hE2Impl, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowEqBy_562 : 6 / T ≤ E2 ^ 2 := by
    rw [hPowIdentity_552]
    exact hPowEqBy_222.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hSumUnivSixIdentity : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt hPowEqBy_562
      _ = E2 := Real.sqrt_sq hRpowPosOfPosIdentity_4.le
  have hLeMinIdentity : 0 ≤ √t := Real.sqrt_nonneg t
  have hPrimesGt : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt ht1Impl
  have expInProof_148 : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have hPowIdentity_937 : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowIdentity_448 : E3 ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [hMap_3, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have zMod_269 : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := logInProof_164
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hkeyImpl : 48 * (E2 * √t) ≤ E3 ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hprodImpl : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = E3 ^ 2 := by
      rw [hPowIdentity_937, hPowIdentity_448, hE2Impl, ← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (zMod_269.trans hc) hpos
      _ = E3 ^ 2 := by rw [mul_comm]; exact hprodImpl
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have hrrImpl : r ^ 2 = s := Real.sq_sqrt hs0
  have hSumMemRange_7 : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have hsplit2 : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [hSumMemRange_7]
  rw [hsplit2] at hd
  have hSqrtNonnegIdentity_8 : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have hA0Impl : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have h8Impl : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have hAevalIdentity_20 : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (hRpowLeOneOfOneLeOfNonposIdentity_2.trans hPrimesGt) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hprodImpl : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (E3 * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * E3 ^ 2 := mul_le_mul_of_nonneg_left hkeyImpl (by positivity)
      _ = (E3 * r) ^ 2 := by ring
  calc _ ≤ √((E3 * r) ^ 2) := Real.sqrt_le_sqrt hprodImpl
    _ = E3 * r := Real.sqrt_sq (by positivity)

end ArtinLSeries.SqrtLeSqrtSqSqrtTheory
