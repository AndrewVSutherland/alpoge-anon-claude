import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.MapMonomialPderivMul
set_option autoImplicit false

open Filter

namespace SmoothHypersurfaces.EffectiveFormImpl

theorem sizedInProof_4 : MvPolynomialTotalDegreeCondition_9 → SizedImpl := by
  intro wd ι L _ _ _ y t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, h0, e⟩ := C2Impl.isHomogeneousEqEval y h
    filter_upwards [(wd ι P 0).2.1, (wd ι Q 0).2.1] with b hP hQ
    exact ⟨_, h0, ⟨Q, hQ, rfl⟩, P, hP, e⟩
  obtain ⟨q, h0, h1⟩ := C2Impl.aevalIdentity_17 y h
  refine ⟨?_, ?_⟩
  · filter_upwards [(wd ι 0 0).2.1, (eventually_all_finset q.support).2 fun k _ => (wd ι (q.coeff k) 0).2.1,
      eventually_gt_atTop q.natDegree] with b hz hs hb
    refine ⟨_, (C2Impl.vanishingIdealIff y q h0 h1 hb).1, fun k => ⟨q.coeff k, ?_, rfl⟩, (C2Impl.vanishingIdealIff y q h0 h1 hb).2⟩
    by_cases hk : (k : ℕ) ∈ q.support
    · exact hs k hk
    · rw [Polynomial.notMem_support_iff.1 hk]; exact hz
  · intro _ D hD
    obtain ⟨R, e, f⟩ := C2Impl.opt y t q
    filter_upwards [(wd (Option ι) R 0).2.1] with b hR
    refine ⟨R, hR, e.trans h0, f ▸ h1, fun a => (C2Impl.differentialEqAevalAeval y t (D a) a (hD a) R).trans ?_⟩
    rw [e, h0, map_zero]

end SmoothHypersurfaces.EffectiveFormImpl
