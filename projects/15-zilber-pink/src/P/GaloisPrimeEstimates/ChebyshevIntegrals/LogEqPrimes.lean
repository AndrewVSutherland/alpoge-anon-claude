module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiEqMul
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiLeLog2

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology Set

theorem primesEqPrime_2 (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

theorem ioiEqPrimes_5 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) *
        iocPrime_2 a (rexp v) =
      ∑' p : Nat.Primes, a p * Real.log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have httImpl : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  set t := Real.log x with adicAbvAddLeMax_2
  set t' := Real.log x' with logInProof_204
  set F : ℕ → ℝ → ℝ := fun n v => if n.Prime then a n * Real.log n *
    (max (v - Real.log n) 0 * maxRexpRexp t v - max (v - Real.log n) 0 * maxRexpRexp t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      exact ((integrableOnGtMax_3 _ t ht).sub
        (integrableOnGtMax_3 _ t' ht)).const_mul _
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have hvalImpl : ∀ n, ∫ v in Ioi t, F n v = if n.Prime then a n * Real.log n *
      (regularizedLog (x / n) / x - regularizedLog (x' / n) / x') else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (integrableOnGtMax_3 _ t ht)
        (integrableOnGtMax_3 _ t' ht), ← ioiIdentity_13 hx0 hn0Impl
        le_rfl, ← ioiIdentity_13 (hx0.trans_le hxx) hn0Impl httImpl]
    · simp [hF, hn]
  have houseNonneg : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp only [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (rexpNonneg httImpl v).1
    · exact le_rfl
  have hW : IntegrableOn (fun v => (maxRexpRexp t v - maxRexpRexp t' v) *
      iocPrime_2 a (rexp v)) (Ioi t) :=
    integrableOnGtLog hx hxx (continuousGtIocPrime_4 a)
      (iocPrimeNonneg ha)
      (fun v => (iocPrimeBound ha' v).trans (iocPrimeLeLog v))
  have nonnegativeLeMax : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (maxRexpRexp t v - maxRexpRexp t' v) * iocPrime_2 a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    have hK' : rexp v < (max K N : ℕ) + 1 := by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith
    rw [iocPrimeEqPrimes_2 a hK', Finset.mul_sum]
    have hsub : (Finset.range N).filter Nat.Prime ⊆ primesInProof_6 (max K N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [primesInProof_6, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (maxRexpRexp t v - maxRexpRexp t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ primesInProof_6 (max K N), (maxRexpRexp t v - maxRexpRexp t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (rexpNonneg httImpl v).1
              (mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) (le_max_right _ _))
  have hRangeEqSumNonneg : Summable fun n => ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (maxRexpRexp t v - maxRexpRexp t' v) *
      iocPrime_2 a (rexp v)) (fun n => setIntegral_nonneg measurableSet_Ioi
        fun v _ => houseNonneg n v) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ => hint n) hW measurableSet_Ioi
      fun v _ => nonnegativeLeMax N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n =>
    integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (houseNonneg n v))
  have hsum : Summable fun n => ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) := by
    simp_rw [hnorm]
    exact hRangeEqSumNonneg
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have hptImpl : ∀ v, ∑' n, F n v =
      (maxRexpRexp t v - maxRexpRexp t' v) * iocPrime_2 a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : v < Real.log n := by
          rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith)]
        ring
      · rfl
    rw [tsum_eq_sum hz, iocPrimeEqPrimes_2 a (N := N) (by linarith), Finset.mul_sum,
      primesInProof_6, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs
    · ring
    · ring
  calc ∫ v in Ioi t, (maxRexpRexp t v - maxRexpRexp t' v) * iocPrime_2 a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [hptImpl]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * Real.log n *
          (regularizedLog (x / n) / x - regularizedLog (x' / n) / x') else 0 :=
        tsum_congr hvalImpl
    _ = _ := (primesEqPrime_2 fun n => a n * Real.log n *
          (regularizedLog (x / n) / x - regularizedLog (x' / n) / x')).symm

theorem logEqPrimes {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ioiRexp_3 a α (Real.log x') - ioiRexp_3 a α (Real.log x) =
      (∑' p : Nat.Primes, a p * Real.log p *
          (regularizedLog (x / p) / x - regularizedLog (x' / p) / x')) -
        4 * α * Real.log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have httImpl : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hContDiffOnIdentity : Continuous fun v => iocPrime_2 a (rexp v) * rexp (-v) :=
    (continuousGtIocPrime_4 a).mul (continuous_exp.comp continuous_neg)
  have coneInProof_47 : ∀ v, |iocPrime_2 a (rexp v) * rexp (-v)| ≤ 2 := fun v => by
    simpa using iocPrimeExp_2 ha ha' le_rfl zero_le_one v
  have SubDegCondition : IntegrableOn (fun v => iocPrime_2 a (rexp v) * rexp (-v) *
      (maxRexp (Real.log x) v - maxRexp (Real.log x') v)) (Ioi 0) :=
    ((integrableOnGtMaxRexp hContDiffOnIdentity coneInProof_47 (Real.log x') 0).sub
      (integrableOnGtMaxRexp hContDiffOnIdentity coneInProof_47 (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have countInProof : IntegrableOn (fun v => α * (maxRexp (Real.log x) v - maxRexp (Real.log x') v))
      (Ioi 0) :=
    ((integrableOnGtMaxRexp (continuous_const (y := α)) (M := |α|)
      (fun _ => le_rfl) (Real.log x') 0).sub (integrableOnGtMaxRexp
        (continuous_const (y := α)) (M := |α|) (fun _ => le_rfl) (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hzeroImpl : ∫ v in Ioi 0, iocPrime_2 a (rexp v) * rexp (-v) *
      (maxRexp (Real.log x) v - maxRexp (Real.log x') v) =
      ∫ v in Ioi (Real.log x), (maxRexpRexp (Real.log x) v - maxRexpRexp (Real.log x') v) *
        iocPrime_2 a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := Real.log x)) measurableSet_Ioi
      (SubDegCondition.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (SubDegCondition.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (Real.log x), iocPrime_2 a (rexp v) * rexp (-v) *
        (maxRexp (Real.log x) v - maxRexp (Real.log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v hvImpl => by
        rw [maxRexpEqZero hvImpl.2, maxRexpEqZero (hvImpl.2.trans httImpl), sub_zero, mul_zero]]
      exact integral_zero _ _
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [maxRexpRexp]
    ring
  unfold ioiRexp_3
  rw [ioiRexpEqIoi (lipschitzWithInProof_8 ha ha' hα hα')
    (hasDerivAtIocPrime a α) (continuousGtIocPrime_2 a α)
    (iocPrimeExp_2 ha ha' hα hα') ht httImpl]
  have hsplit : ∫ v in Ioi 0, (iocPrime_2 a (rexp v) * rexp (-v) - α) *
      (maxRexp (Real.log x) v - maxRexp (Real.log x') v) =
      (∫ v in Ioi 0, iocPrime_2 a (rexp v) * rexp (-v) *
        (maxRexp (Real.log x) v - maxRexp (Real.log x') v)) -
      ∫ v in Ioi 0, α * (maxRexp (Real.log x) v - maxRexp (Real.log x') v) := by
    rw [← integral_sub SubDegCondition countInProof]
    congr 1
    funext v
    ring
  rw [hsplit, integral_const_mul, ioiEqMul ht httImpl, hzeroImpl,
    ioiEqPrimes_5 ha ha' hx hxx, Real.log_div (by linarith) hx0.ne']
  ring

end ZeroFreeHalfPlane
