import P.CurvesOverFunctionFields.PlacesAndReductionData.GenusLogBoundCondition

noncomputable section

namespace Arithmetic.ModuliHeights

open FunctionFieldCurves IntermediateField

def intermediateFieldInProof_59 (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] : IntermediateField k Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[k] Ω') (j j' : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j → AlgebraMapSubmoduleCondition e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

def DegreeBoundCondition : Prop :=
  (∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F], 2 ≤ genusImpl Ω F →
    (intermediateFieldInProof_59 k Ω F).FG ∧ Algebra.trdeg k (intermediateFieldInProof_59 k Ω F) ≤ (3 * genusImpl Ω F - 3 : ℕ)) ∧
  ∀ g ≥ 2, ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra k ℂ] [Algebra k Ω]
    [IsScalarTower k ℂ Ω] [Algebra Ω F], FilterCondition Ω F g → Algebra.trdeg k (intermediateFieldInProof_59 k Ω F) = (3 * g - 3 : ℕ) ∧
      (intermediateFieldInProof_59 k Ω F : Set Ω) ⊆ logBound_13 Ω F ∧ Algebra.IsAlgebraic (adjoin ℂ (intermediateFieldInProof_59 k Ω F : Set Ω)) Ω

end Arithmetic.ModuliHeights
