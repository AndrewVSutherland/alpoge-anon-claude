module

public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.ArithmeticFunctionVonMangoldt

@[expose] public section

namespace ZeroFreeHalfPlane

open Real Filter Topology

noncomputable def primeLog_3 (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then Real.log n * (n : ℝ) ^ (-(1 + ε)) else 0

theorem primeLogNonneg (ε : ℝ) (n : ℕ) : 0 ≤ primeLog_3 ε n := by
  unfold primeLog_3
  split_ifs with hn
  · exact mul_nonneg (Real.log_natCast_nonneg n) (by positivity)
  · exact le_rfl

theorem summablePrimeLog {ε : ℝ} (hε : 0 < ε) : Summable (primeLog_3 ε) := by
  have hs : Summable (fun n : ℕ => (2 / ε) * (n : ℝ) ^ (-(1 + ε / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (primeLogNonneg ε) (fun n => ?_) hs
  unfold primeLog_3
  split_ifs with hn
  · have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn.pos
    have differentiableOnEqExp : Real.log n ≤ (n :  ℝ) ^ (ε / 2) / (ε / 2) :=
      Real.log_le_rpow_div hn0Impl.le (by linarith)
    calc Real.log n * (n : ℝ) ^ (-(1  + ε))
        ≤ (n : ℝ) ^ (ε / 2) / (ε /    2) * (n : ℝ) ^ (-(1 + ε)) :=
          mul_le_mul_of_nonneg_right  differentiableOnEqExp (by positivity)
      _ = (2 / ε) * (n : ℝ) ^ (-(1    + ε / 2)) := by
          have e : (n : ℝ) ^ (ε /     2) * (n : ℝ) ^ (-(1 + ε)) = (n : ℝ) ^ (-(1 + ε / 2)) := by
            rw [← Real.rpow_add hn0Impl]
            ring_nf
          rw [← e]
          ring
  · positivity

theorem primeLogEqPrimes (ε : ℝ) :
    ((∑' n, primeLog_3 ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, primeLog_3 ε n = ∑' p : Nat.Primes, Real.log p * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by by_contra h; exact hn (by simp only [Set.mem_ofPred_eq] at h; simp [primeLog_3, h]))]
    exact tsum_congr fun p => by simp [primeLog_3, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem primeLogPos :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑' n, primeLog_3 ε n ≤ C / ε := by
  obtain ⟨h, hh, hsum⟩ := primesEqDeriv
  obtain ⟨R, hR, hR'⟩ := analyticAtEqAdd
  set K := ‖R 1 - h 1‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hc : ContinuousAt (fun w => R w - h w) 1 :=
    hR.continuousAt.sub (hh 1 (by norm_num)).continuousAt
  have valuationAlgebraMap_5 : ∀ᶠ w in 𝓝 (1 : ℂ), ‖R w - h w‖ < K :=
    hc.norm.eventually (eventually_lt_nhds (by linarith))
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Set.mem_compl_singleton_iff, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
      have : (0 : ℝ) < ε := hε
      linarith
  refine ⟨1 + K, by positivity, ?_⟩
  filter_upwards [hw.eventually (hR'.and (valuationAlgebraMap_5.filter_mono nhdsWithin_le_nhds)),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε ⟨heq, hb⟩ hε hSubMemPow
  have hε0 : (0 : ℝ) < ε := hε
  have hIsCoprimeIffSupEq : ε < 1 := hSubMemPow
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with starInProof_8
  have hreImpl : 1 < w.re := by
    rw [starInProof_8, Complex.ofReal_re]
    linarith
  have hwmImpl : w - 1 = (ε : ℂ) := by
    rw [starInProof_8]
    push_cast
    ring
  have key : ((∑' n, primeLog_3 ε n : ℝ) : ℂ) = 1 / (ε : ℂ) + (R w - h w) := by
    rw [primeLogEqPrimes, hsum w hreImpl, heq, hwmImpl]
    ring
  have hinv : ‖1 / (ε : ℂ)‖ = 1 / ε := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  calc ∑' n, primeLog_3 ε n ≤ ‖((∑' n, primeLog_3 ε n : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
    _ = ‖1 / (ε : ℂ) + (R w - h w)‖ := by rw [key]
    _ ≤ ‖1 / (ε : ℂ)‖ + ‖R w - h w‖ := norm_add_le _ _
    _ ≤ 1 / ε + K := by rw [hinv]; exact add_le_add_right hb.le _
    _ ≤ (1 + K) / ε := by
        rw [add_div]
        refine add_le_add_right ((le_div_iff₀ hε0).mpr ?_) _
        nlinarith

end ZeroFreeHalfPlane
