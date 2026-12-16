module
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem logNonneg_53 {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have hsTImpl : 0 ≤ √T := Real.sqrt_nonneg T
  have hPowEqSqSqrt : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have coefficientNormInProof : 1 ≤ T + 1 := by linarith
  have hPowIdentity_131 : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have cardInProof_125 : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN coefficientNormInProof
  have hLeTransIdentity_6 : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ hPowIdentity_131]
    nlinarith
  have realInProof_47 : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have hPowEqLeSelfPow_28 : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have factorialInProof_189 : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have hEquivEqBy : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hR2Impl : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have hSLeMul : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left hR2Impl hNpos.le
      _ = 22 * N * (T + 1) / ε := by ring
  have hSPos : 0 < N * (R + 2) := mul_pos hNpos (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have hLogEqBy_5 : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ hPowIdentity_131.le
          nlinarith
  have hAevalGtElim : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have hKle : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hSLeMul (by positivity)) hLogEqBy_5 hLogNonneg (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) hSPos.le) hLogNonneg
  have hSqrtEqMulSelfSqrt : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have polynomialCondition_12 : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have realInProof_92 : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN realInProof_47
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left realInProof_92 (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left hSqrtEqMulSelfSqrt hNpos.le
  have hPowIdentity_235 : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have hSqNonnegIdentity : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem mulLeDist (w : PairMemDomUpperData) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).integralIdentity n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → MixedSampleSpace → Γ) (hY : IsUniformLocal fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n L2Point.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hPullEqCover, overIndep_2⟩ := iffCardSubmoduleIndep.mp hY
  have hLoc : ∀ j, Loc (Y j) := fun j => (hPullEqCover j).1
  have hLogIdentity_41 : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (hPullEqCover j).H
  have hHt : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have hsTImpl : 0 ≤ √T := Real.sqrt_nonneg T
  have hPowEqSqSqrt : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with hSubmoduleConditionEqMaxSubmodule
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have hPowIdentity_144 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [hSubmoduleConditionEqMaxSubmodule, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.IsHomogeneousSubalgebraCondition (entropyFiltration w.A.toGaussianGeometry (Y j)) R B₀ ε := by
    intro j _
    refine algebraMapInProof_9 w (hLoc j) hPowIdentity_144 hε hSubMemPow ?_
    rw [hLogIdentity_41 j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (entropyFiltration w.A.toGaussianGeometry (Y j)).firstMoment = 0 :=
    fun j _ => (w.A.toGaussianGeometry.normIdentity (setoidKer (hLoc j))).1
  obtain ⟨v, aevalPderiv_4, hValuationPolynomial, hDotProductComm⟩ := isRatLeSuppLog_2 w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => entropyFiltration w.A.toGaussianGeometry (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε hSubMemPow hR1 rfl rfl
  let ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A :=
    { supp := {ℓ}
      n := Function.update (fun hMap_8 => (w.A.pl hMap_8).isUnitIffEval 0) ℓ n
      integralIdentity := by
        intro hMap_8
        by_cases h : hMap_8 = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl hMap_8).integralIdentityIdentity 0 0).2.1 }
  have hbs : ∀ y, boundedDegreeMembership ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [boundedDegreeMembership, ν]
  have htsImpl : suppLog_2 ν = Real.log ℓ * dist n L2Point.o := by
    simp [suppLog_2, ν]
  have hSuppLogEqLog : w.d.suppLog ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [ArakelovDegree.suppLog, ν]
  have h1 := hDotProductComm ν
  rw [hSuppLogEqLog, htsImpl] at h1
  simp only [hbs] at h1
  have hD := w.d.valueNonneg_4 aevalPderiv_4.fin
  have prodMulDistribHprod : boxSum (Finset.univ : Finset (Fin N)) (fun j => entropyFiltration w.A.toGaussianGeometry (Y j)) =
      entropyFiltration w.A.toGaussianGeometry (fun ω j => Y j ω) := by
    rw [← yIdentity w.A.toGaussianGeometry overIndep_2 hLoc]
    unfold normLeBoundedContinuousFunction
    simp
  have hnb : radius (boxSum (Finset.univ : Finset (Fin N)) (fun j => entropyFiltration w.A.toGaussianGeometry (Y j))) ≤ √(N * T) := by
    rw [prodMulDistribHprod]
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hY.1
    rw [hHt] at h2
    rw [← Real.sqrt_sq (valueNonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have fullCondition : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [fullCondition] at h1 hValuationPolynomial
  have hdn : 0 ≤ dist n L2Point.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n L2Point.o := by
    have hv1 : radius v ≤ dist v (boxSum (Finset.univ : Finset (Fin N)) (fun j => entropyFiltration w.A.toGaussianGeometry (Y j))) +
        radius (boxSum (Finset.univ : Finset (Fin N)) (fun j => entropyFiltration w.A.toGaussianGeometry (Y j))) := by
      simp only [RadialMetricAction.radius]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ radius v.shiftByNegFirstMoment * dist n L2Point.o := (w.A.pl ℓ).distBound_13 v n
      _ ≤ radius v * dist n L2Point.o := mul_le_mul_of_nonneg_right (L2Filtration.rBound_2 (subEqOne w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n L2Point.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have hLe_53 : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hLe_53
  have hLogIdentity_3 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hAbsPosIdentity : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set CoeffConstantZeroCondition : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (Y j)) n with hSb
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (Y j)) n = Real.log ℓ * CoeffConstantZeroCondition := by
    rw [hSb, Finset.mul_sum]
  have hLbImpl := mul_le_mul_of_nonneg_left hbv hAbsPosIdentity.le
  have hSecondIdentity_2 := mul_le_mul_of_nonneg_left hθs hAbsPosIdentity.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n L2Point.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * CoeffConstantZeroCondition := hSecondIdentity_2
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n L2Point.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n L2Point.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n L2Point.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n L2Point.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n L2Point.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ hAbsPosIdentity]
    nlinarith
  have hc := logNonneg_53 hN1 hT hε hSubMemPow
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, hSubmoduleConditionEqMaxSubmodule, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, hSubmoduleConditionEqMaxSubmodule, hT₀]
    exact hc.2
  have hdivImpl : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ hAbsPosIdentity]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end ZeroFreeHalfPlane
