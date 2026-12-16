module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def toMultilinearMapExteriorPower (g : ℕ) :
    Ω[K⁄L] [⋀^Fin g]→ₗ[K] (⋀[K']^g Ω[K'⁄L']) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      (fun _ => KaehlerDifferential.map L L' K K')
  map_eq_zero_of_eq' v i j hvImpl hij := by
    exact (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
      (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [hvImpl]) hij

private def exteriorPowerAlternatingMapLinear_6 (g : ℕ) : (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[K']^g Ω[K'⁄L']) :=
  exteriorPower.alternatingMapLinearEquiv (toMultilinearMapExteriorPower (L := L) (L' := L') g)

private theorem topFormModelMapSmul [NumberField L] {g : ℕ} (m : TopFormModel L K g) :
    exteriorPowerAlternatingMapLinear_6 (L := L) (L' := L') (K' := K') g m.natDegreeIdentity = m.algebraMapCoeff L' K' := by
  rw [TopFormModel.natDegreeIdentity, TopFormModel.algebraMapCoeff, map_smul, exteriorPowerAlternatingMapLinear_6,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← algebraMap_smul K']
  congr 1
  change (exteriorPower.ιMulti K' g) (fun j => KaehlerDifferential.map L L' K K'
    (KaehlerDifferential.D L K (m.coord j : K))) = _
  simp only [KaehlerDifferential.map_D]

theorem arithmeticAbelianHeights_137 : NumberFieldTopFormModelCondition_10 := by
  intro g L K _ _ _ _ m m' h L' K' _ _ _ _ _ _ _ _
  rw [← topFormModelMapSmul, ← topFormModelMapSmul, show m.natDegreeIdentity = m'.natDegreeIdentity from h]

end Arithmetic.AbelianHeights
