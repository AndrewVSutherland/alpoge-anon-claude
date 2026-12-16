module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.SqrtOneLeMinTheory

theorem algebraMapBound_7 {ι : Type} (S : Finset ι) (wt smImpl : ι → ℝ) {T β N z ε algebraMapInProof mapDomainEqDegree E₀ hOnePointDistinct_2 : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (hAlgebraMapLeT : 1 ≤ algebraMapInProof) (hcLT : algebraMapInProof ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (hOneBound_64 : 1 ≤ hOnePointDistinct_2) (hz0Impl : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (hsmImpl : ∀ p ∈ S, 0 ≤ smImpl p)
    (hValueNonneg_69 : 0 ≤ E₀) (distInProof_12 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (hOnePointDistinct_2 * N)) (hValueNonneg_99 : 0 ≤ mapDomainEqDegree)
    (htwImpl : mapDomainEqDegree ≤ ∑ p ∈ S, wt p * (min (smImpl p) (β * T) * Real.sqrt (hOnePointDistinct_2 * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * mapDomainEqDegree + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + 1 / T ^ 20) * Real.sqrt (hOnePointDistinct_2 * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * mapDomainEqDegree ≤
      N * ∑ p ∈ S, wt p * (hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * Real.sqrt z + β / T ^ 3)) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hAlgebraMapNonneg : 0 ≤ algebraMapInProof := by linarith
  have hRestrictNormalEqPowOrderOfEqOne : algebraMapInProof ^ 2 ≤ T := (pow_le_pow_right₀ hAlgebraMapLeT (by norm_num : 2 ≤ 10)).trans hcLT
  have hSubalgebraEqLeTrans_11 : algebraMapInProof ≤ T := by
    have : algebraMapInProof ≤ algebraMapInProof ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ hOnePointDistinct_2 * N := by nlinarith
  have hValueNonnegIdentity_4 : 0 ≤ hOnePointDistinct_2 * N := by linarith
  have ha1Impl : 1 ≤ Real.sqrt (hOnePointDistinct_2 * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have ha2Impl : Real.sqrt (hOnePointDistinct_2 * N) ^ 2 = hOnePointDistinct_2 * N := Real.sq_sqrt hValueNonnegIdentity_4
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have hsTImpl : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hT0Impl.le
  have hsq : Real.sqrt (hOnePointDistinct_2 * N * z) = Real.sqrt (hOnePointDistinct_2 * N) * Real.sqrt z := Real.sqrt_mul hValueNonnegIdentity_4 z
  rw [hsq] at htwImpl
  rw [one_div]
  have ncardInProof_5 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ coefficientNormInProof hk
  have hPowEqOneLePow_39 : 1 ≤ T ^ k := one_le_pow₀ coefficientNormInProof
  have memComplSingletonIff : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) ncardInProof_5 5
  have hPowEqPowLePowRight_186 : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ hPowEqOneLePow_39 (by norm_num)
  have hFu : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) memComplSingletonIff
  have hMvPolynomialIdentity_17 : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) hPowEqPowLePowRight_186
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have hValueNonneg : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (hOnePointDistinct_2 * N) with mvPowerSeriesSlice
  set s := Real.sqrt z with hs_defImpl
  set u := (T ^ 20)⁻¹ with starProjectionInProof
  set F := ((T ^ k) ^ 5)⁻¹ with spaceCircleMap
  set δ := ((T ^ k) ^ 20)⁻¹ with mvPolynomialEval_50
  have ha0 : 0 ≤ a := by linarith
  have depCondition_6 : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have h6Impl : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right depCondition_6 h6Impl
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F ≤ 430 * T * u := by
    have e1 : algebraMapInProof * δ ≤ T * u := mul_le_mul hSubalgebraEqLeTrans_11 (hMvPolynomialIdentity_17.trans hFu) hValueNonneg hT0Impl.le
    have e2 : algebraMapInProof ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right hRestrictNormalEqPowOrderOfEqOne hu0.le
    have e3Impl : algebraMapInProof * F ≤ T * u := mul_le_mul hSubalgebraEqLeTrans_11 hFu hF0 hT0Impl.le
    linarith
  have hClosedBallMembership : 0 ≤ 340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F := by
    have := mul_nonneg hAlgebraMapNonneg hValueNonneg
    have := mul_nonneg (sq_nonneg algebraMapInProof) hu0.le
    have := mul_nonneg hAlgebraMapNonneg hF0
    linarith
  have hMvPolynomialEqTotalDegreeX : (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * T ^ 5 ≤ 1 := by
    calc (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have hAlgebraMapEqBy_50 : (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * T ^ 2 * T ^ 3
        = (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * T ^ 5 := by ring
      _ ≤ 1 := hMvPolynomialEqTotalDegreeX
  have commuteInProof_57 : 30 * δ + 80 * algebraMapInProof ^ 2 * u * a + 310 * algebraMapInProof * δ + 10 * algebraMapInProof * E₀ ≤
      (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * a := by
    have r1 := mul_nonneg hValueNonneg (sub_nonneg.2 hAlgebraMapLeT)
    have r2 := mul_nonneg (mul_nonneg hAlgebraMapNonneg hValueNonneg) (sub_nonneg.2 ha1Impl)
    have addBound : algebraMapInProof * E₀ ≤ algebraMapInProof * (F * a) := mul_le_mul_of_nonneg_left distInProof_12 hAlgebraMapNonneg
    nlinarith
  have htermImpl : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ smImpl p → m ≤ β * T →
      (30 * δ + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 hm2Impl
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * algebraMapInProof ^ 2 * ε * (hOnePointDistinct_2 * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) hValueNonnegIdentity_4) hs0
    have colIdentityMemValuationSubring : 80 * algebraMapInProof ^ 2 * ε * a * (m * (a * s)) ≤ N * hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s) := by
      calc 80 * algebraMapInProof ^ 2 * ε * a * (m * (a * s)) = (80 * algebraMapInProof ^ 2 * ε * (hOnePointDistinct_2 * N) * s) * m := by
            rw [← ha2Impl]; ring
        _ ≤ (80 * algebraMapInProof ^ 2 * ε * (hOnePointDistinct_2 * N) * s) * smImpl p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s) := by ring
    have logInProof_149 : 0 ≤ β * T := mul_nonneg hβ hT0Impl.le
    have BinaryPolynomialImpl : (30 * δ + 80 * algebraMapInProof ^ 2 * u * a + 310 * algebraMapInProof * δ + 10 * algebraMapInProof * E₀) * (m * (a * s)) ≤
        N * hOnePointDistinct_2 * (β / T ^ 3) := by
      calc (30 * δ + 80 * algebraMapInProof ^ 2 * u * a + 310 * algebraMapInProof * δ + 10 * algebraMapInProof * E₀) * (m * (a * s))
          ≤ ((340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right commuteInProof_57 hmas
        _ = (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * (hOnePointDistinct_2 * N) * (m * s) := by
            rw [← ha2Impl]; ring
        _ ≤ (340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * (hOnePointDistinct_2 * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hm2Impl hsTImpl hs0 logInProof_149) (mul_nonneg hClosedBallMembership hValueNonnegIdentity_4)
        _ = (hOnePointDistinct_2 * N * β) * ((340 * algebraMapInProof * δ + 80 * algebraMapInProof ^ 2 * u + 10 * algebraMapInProof * F) * T ^ 2) := by ring
        _ ≤ (hOnePointDistinct_2 * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left hAlgebraMapEqBy_50 (mul_nonneg hValueNonnegIdentity_4 hβ)
        _ = N * hOnePointDistinct_2 * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * algebraMapInProof ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * algebraMapInProof ^ 2 * u * a + 310 * algebraMapInProof * δ + 10 * algebraMapInProof * E₀) * (m * (a * s)) := by ring
      _ ≤ N * hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s) + N * hOnePointDistinct_2 * (β / T ^ 3) := add_le_add colIdentityMemValuationSubring BinaryPolynomialImpl
      _ = N * (hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s + β / T ^ 3)) := by ring
  have hC0Impl : 0 ≤ 30 * δ + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg hAlgebraMapNonneg (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hAlgebraMapNonneg) h2
    linarith
  calc 30 * δ * mapDomainEqDegree + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ) * mapDomainEqDegree
      = (30 * δ + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ)) * mapDomainEqDegree := by ring
    _ ≤ (30 * δ + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (smImpl p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left htwImpl hC0Impl
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * algebraMapInProof * (2 * (4 * algebraMapInProof * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (smImpl p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact htermImpl p hp _ (le_min (hsmImpl p hp) (mul_nonneg hβ hT0Impl.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (hOnePointDistinct_2 * (80 * algebraMapInProof ^ 2 * ε * smImpl p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.SqrtOneLeMinTheory
