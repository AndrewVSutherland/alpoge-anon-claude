module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiIdentity2
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.SumIdentity
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.PrimesEqToFinset

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology NumberField


theorem existsNNRealLipschitzOnWith_3 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (iocPrimeRexp a α) (Set.Ici 0) :=
  ⟨2, (lipschitzWithInProof_8 ha ha' hα hα').lipschitzOnWith⟩

theorem ioiEqPrimes_2 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (iocPrimeRexp a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [ioiIdentity_9 ha ha' hs, ioiIdentity_14 ha ha' hs,
    ioiEqPrimes ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem xBound_12 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |ioiRexp_3 a α (Real.log x') - ioiRexp_3 a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (regularizedLog (x / p) / x - regularizedLog (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [logEqPrimes ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem sumIdentity_372 {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ioiRexp_3 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, ioiRexp_3 (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (iocPrimeRexp (a i) (α i)) := fun i =>
    lipschitzWithInProof_8 (ha i) (ha' i) (hα i) (hα' i)
  unfold ioiRexp_3
  rw [show iocPrimeRexp (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, iocPrimeRexp (a i) (α i) v from
    funext fun v => sumIdentity_253 s a α v]
  exact sumIdentity_421 s (fun k => by fin_cases k <;> norm_num) hL ht

theorem subLeRexp_2 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |ioiRexp_3 a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨ioiRexp_3 a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (regularizedLog (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have ht0Impl : 0 ≤ t := by linarith
  have hidImpl := logEqPrimes ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp ht0Impl)
  rw [Real.log_one, Real.log_exp] at hidImpl
  have htsImpl : ∑' p : Nat.Primes, a p * Real.log p * (regularizedLog (1 / p) / 1 -
      regularizedLog (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (regularizedLog (1 / n) / 1 -
        regularizedLog (rexp t / n) / rexp t)) else 0 := by
    rw [← primesEqToFinset hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (regularizedLog (1 / n) / 1 -
      regularizedLog (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (regularizedLog (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (regularizedLog (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [htsImpl, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at hidImpl
  have hS : ioiRexp_3 a 0 t - (ioiRexp_3 a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (regularizedLog (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (regularizedLog (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have hytImpl : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := maxLeOrGt            hy0 hytImpl ht0Impl
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have ha1Impl : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|regularizedLog (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) ht0Impl) (Real.exp_pos _).le

end ZeroFreeHalfPlane
