module

public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

theorem cardBound_17 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (X : ∀ α, MixedSampleSpace → ZMod (q α))
    (hX : IsUniformLocal fun ω α => X α ω) : radius (w.spanUniv_2 J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact xIdentity _
  have h0 : boxSum Finset.univ (fun _ : σ => (0 : w.A.M.F)) = 0 := by
    unfold boxSum
    exact hz _
  have hU : ∀ α, IsUniformLocal (X α) := fun α => ((iffCardSubmoduleIndep.mp hX).1 α)
  have hlip := distBound_7 Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.A.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ => PairMemDomUpperData.AtTopMeasureCondition.filterLeB w (J α) (hU α)
  calc radius (w.spanUniv_2 J X) = dist (boxSum Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem algebraMapBound_2 {T N k z ε β ζ valuationSubringInProof_6 δ : ℝ} (hT : 100 ≤ T) (hk1Impl : 1 ≤ k) (hk : k ≤ T)
    (hz0Impl : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N) (hβ : N ≤ β)
    (hValueNonneg_2 : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ valuationSubringInProof_6) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * (ε * √k) * (10 * min valuationSubringInProof_6 (β * T) * √(k * z)) +
        (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * min valuationSubringInProof_6 (β * T) * √(k * z)) ≤
      N * k * (β / T + 100 * ε * valuationSubringInProof_6 * √z) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hk0Impl : 0 ≤ k := by linarith
  have hPowLeT_3 : 1 ≤ T ^ 9 := one_le_pow₀ coefficientNormInProof
  have hN1 : 1 ≤ N := le_trans hPowLeT_3 hN
  have inlInr : 0 < N := by linarith
  have filterInProof_54 : 0 < β := by linarith
  have logInProof_149 : 0 ≤ β * T := by positivity
  set m := min valuationSubringInProof_6 (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 logInProof_149
  have hm1 : m ≤ valuationSubringInProof_6 := min_le_left _ _
  have hm2Impl : m ≤ β * T := min_le_right _ _
  have hMulEqSqrtMul : √(k * z) = √k * √z := Real.sqrt_mul hk0Impl z
  have hValuationIdentityEqAdd : √k * √k = k := Real.mul_self_sqrt hk0Impl
  have hMulEqBy_17 : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq hT0Impl.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz hz0Impl hT0Impl.le
      _ = T ^ 2 := by ring
  have hMulEqMulSelfSqrt : √N * √N = N := Real.mul_self_sqrt inlInr.le
  have hSumBoundNonneg : 0 ≤ √N := Real.sqrt_nonneg N
  have hSqrtEqSqrtLeSqrt : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have hByIdentity_78 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := hMulEqMulSelfSqrt
  have hSqrtEqSqrtPos : 0 ≤ √T := Real.sqrt_nonneg T
  have hUnfoldIdentity_4 : 0 ≤ √z := Real.sqrt_nonneg z
  have hSqrtNonnegIdentity : 0 ≤ √k := Real.sqrt_nonneg k
  have hMulEqSqrtNonneg : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have h10Impl : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have hZeroLeIdentity_2 : 0 ≤ 10 * m * √(k * z) := by positivity
  have hTT : 10000 ≤ T ^ 2 := by nlinarith
  have hbig : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) inlInr.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt hT0Impl.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have h6Impl : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * valuationSubringInProof_6 * √z := by
    rw [hMulEqSqrtMul]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, hValuationIdentityEqAdd]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * valuationSubringInProof_6 * √z := by
    rw [hMulEqSqrtMul]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, hValuationIdentityEqAdd]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have hkbImpl : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [hMulEqMulSelfSqrt]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hD : 16 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have coefficientNormInProof_3 : 0 < T ^ 5 := by positivity
    have e1 : 16 * N ^ 2 * (1 / (N * T ^ 5)) = 16 * N / T ^ 5 := by field_simp <;> ring
    rw [e1]
    have h3 : 16 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 16 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left h10Impl (by positivity)
    have h4 : 16 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ coefficientNormInProof_3 (by positivity)]
      have hkT : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) hk1Impl
      have hT2Impl : 640 ≤ k * T ^ 2 := by linarith
      have hMulIdentityEqSqrt : 0 ≤ N * β * T ^ 3 := by positivity
      calc 16 * N * (10 * (β * T) * T) * (4 * T) = 640 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right hT2Impl hMulIdentityEqSqrt
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      √N * (ε * √k) * (10 * m * √(k * z)) + √N * ζ * (10 * m * √(k * z)) +
        16 * N ^ 2 * δ * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp <;> ring
  have hrhs : N * k * (β / T + 100 * ε * valuationSubringInProof_6 * √z) = N * k * β / T + 100 * N * k * ε * valuationSubringInProof_6 * √z := by
    ring
  have memComplSingletonIff : 0 ≤ 10 * N * k * ε * valuationSubringInProof_6 * √z := by positivity
  rw [hrhs]
  linarith

theorem addLeLog_3 {N R T β G k ε δ : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T)
    (hExpLeMul_5 : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (R + 2)) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * (ε * √k) + 4 * N * δ ≤ 2 * (ε + 1 / T) * √(k * N) := by
  have hT0Impl : 0 < T := by linarith
  have inlInr : 0 < N := by linarith
  have hR0Impl : 0 < R := by linarith
  have hx1 : 1 ≤ N * R * T := by
    have : 1 * 1 * 1 ≤ N * R * T := by gcongr; linarith
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS : N * (R + 2) ≤ 3 * (N * R) := by nlinarith
  have hS0 : 0 < N * (R + 2) := by positivity
  have hValueNonneg : 0 < δ := by rw [hδ]; positivity
  have hValuationEqPowLtOne : N * R * T ≤ (N * R * T) ^ 12 := le_self_pow₀ hx1 (by norm_num)
  have infinitePlaceInProof_41 : 2 * (N * (R + 2)) / δ = 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have differentiableOnEqExp : Real.log (2 * (N * (R + 2)) / δ) ≤ 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [infinitePlaceInProof_41]
    have hpos : 0 < 2 * (N * (R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hAlgebraMapBound_9 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤
      36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by
    have hc : 0 ≤ N * 2000 * (N * (R + 2)) := by positivity
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)
        ≤ N * 2000 * (N * (R + 2)) * (2 * (N * (R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp hc
      _ = 4000 * N ^ 2 * T ^ 5 * (N * (R + 2)) ^ 2 := by ring
      _ ≤ 4000 * N ^ 2 * T ^ 5 * (3 * (N * R)) ^ 2 := by gcongr
      _ = 36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by ring
  have hbig : 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ (N * R * T) ^ 12 := by
    have extInProof_11 : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have hR2Impl : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have hLe_56 : 36000 ≤ T ^ 7 := by
      have : (100 : ℝ) ^ 7 ≤ T ^ 7 := by gcongr
      norm_num at this ⊢; linarith
    have realInProof_33 : N ^ 4 * R ^ 2 * T ^ 5 ≤ N ^ 12 * R ^ 12 * T ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul extInProof_11 hR2Impl (by positivity) (by positivity)) (by positivity)
    calc 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ T ^ 7 * (N ^ 4 * R ^ 2 * T ^ 5) :=
          mul_le_mul_of_nonneg_right hLe_56 (by positivity)
      _ ≤ T ^ 7 * (N ^ 12 * R ^ 12 * T ^ 5) := mul_le_mul_of_nonneg_left realInProof_33 (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hExpLeMul_5)]
    exact hExpLeMul_5
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨?_, le_trans hAlgebraMapBound_9 hbig, le_trans hAlgebraMapBound_9 (le_trans hbig hxL), ?_⟩
  · nlinarith
  ·
    have hk0Impl : 0 ≤ k := by linarith
    have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul hk0Impl]
    have hCardEqOneLeMulOfOneLeOfOneLe : 1 ≤ √(k * N) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      apply Real.sqrt_le_sqrt
      nlinarith
    have h4 : 4 * N * δ = 4 / T ^ 5 := by rw [hδ]; field_simp
    have coefficientNormInProof_3 : 4 / T ^ 5 ≤ 2 / T := by
      rw [div_le_div_iff₀ (by positivity) hT0Impl]
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      nlinarith
    have hPowEqLeTrans_3 : 2 / T ≤ 2 * (1 / T) * √(k * N) := by
      have : 0 ≤ 2 * (1 / T) := by positivity
      calc 2 / T = 2 * (1 / T) * 1 := by ring
        _ ≤ 2 * (1 / T) * √(k * N) := by gcongr
    have hPowEqPowLeOfLeOne : ε * √(k * N) ≤ 2 * ε * √(k * N) := by
      have : 0 ≤ ε * √(k * N) := by positivity
      linarith
    calc √N * (ε * √k) + 4 * N * δ = ε * (√N * √k) + 4 * N * δ := by ring
      _ = ε * √(k * N) + 4 / T ^ 5 := by rw [hsq, h4]
      _ ≤ 2 * ε * √(k * N) + 2 * (1 / T) * √(k * N) := by linarith
      _ = 2 * (ε + 1 / T) * √(k * N) := by ring

end ZeroFreeHalfPlane
