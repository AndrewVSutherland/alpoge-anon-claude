module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma sMulCommClass : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] sMulCommClass

variable (g L K L' K') in
private def exteriorPowerMulti_3 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j hvImpl hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [hvImpl]) hij }

variable (g L K L' K') in
private def exteriorPowerAlternatingMapLinear_2 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (exteriorPowerMulti_3 g L K L' K')

private lemma exteriorPowerEqAlgebraMap (c : K) (x : Fin g → K) :
    exteriorPowerAlternatingMapLinear_2 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, exteriorPowerAlternatingMapLinear_2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [exteriorPowerMulti_3]

theorem topFormModelSmulAssoc : NumberFieldTopFormModelCondition_4 := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (exteriorPowerAlternatingMapLinear_2 g L K L' K') h
  simp only [TopFormModel.natDegreeIdentity, ← smul_assoc, smul_eq_mul] at h'
  rw [exteriorPowerEqAlgebraMap, exteriorPowerEqAlgebraMap, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end Arithmetic.AbelianHeights
