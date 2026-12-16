import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.ComputableSearch.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

theorem hscalarExistsCongrMap : EffectiveData → ProjectiveVarietiesCondition_27 := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.toSchemeBranchSmoothCurveIntegralData
  have s := hscalarImpl.rangeEqIdeal K o.effectiveInProof_4 o.effectiveInProof_3 o.searchInProof_3 (fractionRingSubring K (addGt_3 K hs (coeffEqSupport 1))) hN (addGt_3 K hn (coeffEqSupport 1)) hk hT hp hG hy hτ
  refine continuousAtGt s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, x, t, i, v1, v2, v3, gLePow⟩ =>
    ⟨a none, fun o => a (some o), f, u1, primrecGtUnpair, wittVector none, fun o => wittVector (some o), u4, fun x t h => (hNLeT_2 x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, gLePow⟩,
    fun ⟨a₀, a, f, u1, primrecGtUnpair, u0, wittVector, u4, hNLeT_2, x, t, v, i, gLePow⟩ => ⟨fun o => o.elim a₀ a, f, u1, primrecGtUnpair, Option.forall.2 ⟨u0, wittVector⟩, u4,
      fun x t h1 h2 h3 => (hNLeT_2 x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, gLePow⟩⟩)

end ProjectiveVarieties.C
