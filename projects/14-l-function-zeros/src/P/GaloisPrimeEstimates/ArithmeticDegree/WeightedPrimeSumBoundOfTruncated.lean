module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiLeLog

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology NumberField

theorem weightedPrimeSumBound_of_truncated {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (hsh : PrimeCondition_3 sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (hLe_2 : δ ≤ 1 / 2) (h : TruncatedWeightedPrimeSumBound sh 𝒬 δ) :
    WeightedPrimeSumBound sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := hsh
  have hHP : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have hltInProof : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x hValueNonneg_34 hPowBound_109 hx2 q hq hqA coeffInProof_55 c S hS
  obtain ⟨Z, hZImpl, x', hEvalIffIdentity, hHe_2, hupImpl⟩ := hValueNonneg_34 q hq hqA coeffInProof_55 c
  set ε := x ^ (-δ) with univErase_21
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have hq1Impl : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have hIsIrreducible : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le hq1Impl
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := hEvalIffIdentity
  have hLtOfFloorLt : 1 ≤ x' := hx1.trans hIsIrreducible
  have hMulNeZeroDistinct : 0 < x' := by linarith
  have hClosedBallMembership : 0 < X := by linarith
  have hZ1 : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with filterInProof_60
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with filterInProof_63
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hAlgebraMapEqBy_23 : ∑ p ∈ S₂, sh c p * Real.log p *
      (regularizedLog (x / p) / x - regularizedLog (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (regularizedLog (x / p) / x - regularizedLog (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (regularizedLog (x / p) / x - regularizedLog (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := subNonneg hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (hHP c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log X) v) * logMax_5 S₂ v :=
          logEqIoi (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          ioiLeLog hx1 hX1 hZ1 (logMaxNonneg S₂)
            (fun v => (logMaxLeIocPrime hS₂ v).trans (iocPrimeLeLog v)) fun v hvImpl => by
              unfold logMax_5
              refine Finset.sum_eq_zero fun p hp => ?_
              have realInProof_45 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) realInProof_45
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (regularizedLog (x / p) / x - regularizedLog (X / p) / X) =
      sh c p * Real.log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') +
      sh c p * Real.log p *
        (regularizedLog (x' / p) / x' - regularizedLog (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hSumMemLog_4 : ∑ p ∈ S₁, sh c p * Real.log p *
      (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (subNonneg hx1 hIsIrreducible (by exact_mod_cast hp.pos))
  have hSumMemLog_3 : ∑ p ∈ S₁, sh c p * Real.log p *
      (regularizedLog (x' / p) / x' - regularizedLog (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (regularizedLog (x' / p) / x' - regularizedLog (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (regularizedLog (x' / p) / x' - regularizedLog (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := subNonneg hLtOfFloorLt hHe_2
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (hHP c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (maxRexpRexp (Real.log x') v - maxRexpRexp (Real.log X) v) * logMax_5 S₁ v :=
          logEqIoi (fun p hp => (hS₁ p hp).pos) hLtOfFloorLt hHe_2
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          ioiLeLog_2 hLtOfFloorLt hHe_2 (logMaxNonneg S₁)
            fun v => (logMaxLeIocPrime hS₁ v).trans (iocPrimeLeLog v)
  have hPowBound_109 : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hLogEqBy_17 : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul hPowBound_109 hZImpl (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have hLogEqBy_7 : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ hMulNeZeroDistinct]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have hring : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end ZeroFreeHalfPlane
