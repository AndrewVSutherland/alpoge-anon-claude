module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.LipschitzWith

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology SpaceIsOpenCondition_3

theorem integrableOnGtRexp_7 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrableOnGtRexp hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem sumIdentity_421 {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    ioiRexp_2 a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, ioiRexp_2 a r (D i) t := by
  unfold ioiRexp_2
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrableOnGtRexp_7 hr (hD i) ht

theorem sumIdentity_628 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    iocPrime_2 (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, iocPrime_2 (a i) X := by
  unfold iocPrime_2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem sumIdentity_253 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    iocPrimeRexp (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, iocPrimeRexp (a i) (α i) t := by
  unfold iocPrimeRexp
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (continuousGtIocPrime_2 (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [sumIdentity_628, Finset.sum_mul, Finset.sum_sub_distrib]

end ZeroFreeHalfPlane
