import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
import P.TranscendenceValuations.CurveOrbitPoints.CardBound
import P.TranscendenceValuations.UltraproductPlaces.IntermediateField
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial IntermediateField FunctionFieldHeights Matrix
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan Over OverValuationCondition)
noncomputable section

theorem pullToRingHom_2 : IsAlgClosedPrimeCondition_6 := by
  refine ⟨fun κ _ _ N f => ⟨fun p hp => ?_, fun a b h => isRelPrimeInProof f.pull.toRingHom f.injectivePull f.pullToRingHom h⟩,
    fun κ Ω _ _ _ _ _ _ f _ x hx alg => ?_⟩
  · haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    obtain ⟨q, hq, hq'⟩ := (Ideal.comap_isPrime f.pull.toRingHom (Ideal.span {p})).exists_mem_prime_of_ne_bot (by
      obtain ⟨χ, hm, h⟩ := f.pullToRingHom p
      obtain ⟨i, h1, h2⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hp.ne_zero (Ideal.mem_span_singleton_self p)
        hm.ne_zero h
      exact fun e => h1 (e.le h2))
    have h1 : p ∣ f.pull q := Ideal.mem_span_singleton.1 hq
    have h2 : ∀ a, p ∣ f.pull a ↔ q ∣ a := fun a => ⟨fun h => by_contra fun hn => hp.not_unit
      (isRelPrimeInProof f.pull.toRingHom f.injectivePull f.pullToRingHom (hq'.irreducible.isRelPrime_iff_not_dvd.2 hn) h1 h),
      fun h => h1.trans (map_dvd _ h)⟩
    refine ⟨q, hq', fun h => ?_, h2⟩
    obtain ⟨U, hU, hU'⟩ := f.pullDivisibility h
    exact hU.actionInProof ((h2 U).1 hU')
  · obtain ⟨τ, hτ⟩ := ValuationHeightToolkit.D.subgroupEquiv_2 (k := κ) (y := x) (y' := f.eNNRealIdentity x) (by
      rw [colLeSpan, colLeSpan, (RingHom.injective_iff_ker_eq_bot _).1 hx, eq_comm, eq_bot_iff]
      exact fun A hA => (map_eq_zero_iff _ f.injectivePull).1 (hx.eq_zero_of_aeval_eq_zero _ ((f.aevalIdentity_22 x A).trans hA)))
    refine ⟨τ, τ.bijective, fun l => ⟨hx, alg, ?_⟩⟩
    induction l with
    | zero => exact fun i => (aeval_X x i).symm
    | succ l ih =>
      intro i
      rw [pow_succ, AlgHom.mul_apply, show (τ : Ω →ₐ[κ] Ω) (x i) = aeval x (f.F i) from congrFun hτ i, comp_aeval_apply,
        funext ih]
      exact ((f.pow l).aevalIdentity_22 x (f.F i)).symm

end
end ProjectiveDynamics.CurveOrbitUltraproduct
