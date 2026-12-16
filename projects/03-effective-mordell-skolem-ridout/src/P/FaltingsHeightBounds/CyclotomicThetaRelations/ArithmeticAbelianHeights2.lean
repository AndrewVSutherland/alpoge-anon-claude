module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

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

private lemma algebraMapIdentity_340 (f : Fin (g + 1) → K) :
    exteriorPowerAlternatingMapLinear_2 L K L' K' (exteriorPowerMulti L f) =
      exteriorPowerMulti L' (fun j => algebraMap K K' (f j)) := by
  simp only [exteriorPowerMulti, map_sum, algebraMapIdentity_141, exteriorPowerIdentity, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma topFormModelKaehlerDifferentialEq [NumberField L] (m : TopFormModel L K g) :
    exteriorPowerAlternatingMapLinear_2 L K L' K' (m.algebraMapCoeff L K) = m.algebraMapCoeff L' K' := by
  rw [TopFormModel.algebraMapCoeff, TopFormModel.algebraMapCoeff, algebraMapIdentity_141, exteriorPowerIdentity]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem arithmeticAbelianHeights_87 : NumberFieldTopFormModelCondition_15 := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← algebraMapIdentity_340 L K L' K', h, algebraMapIdentity_141, topFormModelKaehlerDifferentialEq]

end Arithmetic.AbelianHeights
