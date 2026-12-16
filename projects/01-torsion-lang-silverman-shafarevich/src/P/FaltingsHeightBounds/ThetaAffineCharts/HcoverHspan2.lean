module
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def alternatingMapCompLinearMap : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exteriorPowerAlternatingMapLinear_2 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (alternatingMapCompLinearMap L K L' K')

private lemma exteriorPowerIdentity (v : Fin g → Ω[K⁄L]) :
    exteriorPowerAlternatingMapLinear_2 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exteriorPowerAlternatingMapLinear_2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma algebraMapIdentity_141 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exteriorPowerAlternatingMapLinear_2 L K L' K' (k • x) = algebraMap K K' k • exteriorPowerAlternatingMapLinear_2 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

theorem hcoverHspan_2 : NumberFieldTopFormModelCondition_12 (g := g) := by
  intro L K _ _ _ _ m hm
  obtain ⟨c, n, S, hc, hcover, hspanImpl⟩ := hm
  refine ⟨c, hc, ?_⟩
  intro L' _ _ _ K' _ _ _ _ _ _ w' O hO
  obtain ⟨k, hk⟩ := hcover (O.comap (algebraMap K K')) fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply L K K',
      IsScalarTower.algebraMap_apply L L' K']
    apply hO
    rw [← RingOfIntegers.mapRingHom_apply]
    exact w'.valuation_le_one _
  obtain ⟨N, a, u, ha, hω⟩ := hspanImpl k
  refine ⟨N, fun j => algebraMap K K' (a j),
    fun j i => Units.map (algebraMap K K' : K →* K') (u j i), fun j => ?_, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (ha j))
  · have h1 : exteriorPowerAlternatingMapLinear_2 L K L' K' (m.algebraMapCoeff L K) = m.algebraMapCoeff L' K' := by
      rw [TopFormModel.algebraMapCoeff, TopFormModel.algebraMapCoeff, algebraMapIdentity_141, exteriorPowerIdentity]
      simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← h1, hω, algebraMapIdentity_141, map_sum, ← IsScalarTower.algebraMap_apply L K K']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraMapIdentity_141, exteriorPowerIdentity]
    congr 2
    funext i
    simp only [map_smul, KaehlerDifferential.map_D, Units.coe_map, MonoidHom.coe_coe]
    rw [← map_inv₀, algebraMap_smul]

end Arithmetic.AbelianHeights
