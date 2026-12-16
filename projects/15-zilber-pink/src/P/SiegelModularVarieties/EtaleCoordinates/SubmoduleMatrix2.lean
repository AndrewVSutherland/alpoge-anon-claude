import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.EtaleCoordinates

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma continuousOnGt_8 {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => subInProof_4 R w (δ w)) D := by
  have hsum : (fun w => subInProof_4 R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [subInProof_4, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma valueEqZero_1359 {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : MvPolynomialEvalCondition_11 D δ) (hind : MvPolynomialEvalCondition_13 u0 a)
    (hzeroImpl : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * subInProof_4 R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [subInProof_4, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra hNeInProof
  have hg : ∀ z ∈ D, subInProof_4 R z (δ z) = 0 := by
    intro z hzDImpl
    have evalIdentity_510 : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro logHeightLeFinrank
      apply hNeInProof
      intro w hw
      have hMonoIdentity_30 : δ =ᶠ[𝓝 z] 0 := logHeightLeFinrank.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hzDImpl hMonoIdentity_30 hw
    by_contra hgzImpl
    have hcont : ContinuousAt (fun w => subInProof_4 R w (δ w)) z :=
      (continuousOnGt_8 R han.continuousOn).continuousAt (hD.mem_nhds hzDImpl)
    obtain ⟨w, ⟨hInlIdentity_4, hEvalEqZero⟩, hDerivativeEqPos⟩ :=
      ((evalIdentity_510.and_eventually (hcont.eventually_ne hgzImpl)).and_eventually (hD.mem_nhds hzDImpl)).exists
    exact hEvalEqZero ((mul_eq_zero.mp (hsplit w hDerivativeEqPos)).resolve_left (pow_ne_zero _ hInlIdentity_4))
  apply hR
  apply hind
  filter_upwards [hzeroImpl] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, subInProof_4, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma analyticAtGtMvPolynomial_4 {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem submoduleMatrix_43 : submoduleMatrix := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind hzeroImpl => valueEqZero_1359 D δ a u0 hD hc han hN hind hzeroImpl,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v hvImpl => analyticAtGtMvPolynomial_4 (ha v hvImpl) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end SiegelModularVarieties.SequenceOfBlowupsCondition
