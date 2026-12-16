module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IocPrimeExp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.Primes
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiIdentity4
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiEqPrimes

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

theorem existsNNRealLipschitzOnWith :
    ∃ L : NNReal, LipschitzOnWith L iocPrimeExp (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := continuousGtIocPrime_3
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, iocPrimeExp, iocPrimeExp,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => iocPrime (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact iocPrimeLeOne u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem ioiEqPrimes_3 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (iocPrimeExp t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [ioiIdentity_10 hs, ioiIdentity_16 hs,
    ioiEqPrimes_4 (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end ZeroFreeHalfPlane
