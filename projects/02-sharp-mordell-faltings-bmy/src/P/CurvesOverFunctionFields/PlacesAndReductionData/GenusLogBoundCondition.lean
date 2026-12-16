import P.CurvesOverFunctionFields.PlacesAndReductionData.Place

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField

structure AlgebraMapSubmoduleCondition {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (i : k →+* k') (j : F →+* F') : Prop where
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  gen : adjoin k' (Set.range j) = ⊤
  free : ∃ x, Transcendental k' (j x)

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def logBound_13 : IntermediateField ℂ Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j → AlgebraMapSubmoduleCondition e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

structure FilterCondition (g : ℕ) : Prop where
  aevalEqAlgebraMap : IrreducibleSubmoduleCondition Ω F
  genusIdentity : genusImpl Ω F = g
  dim : Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ)
  alg : Algebra.IsAlgebraic (logBound_13 Ω F) Ω

def FilterConditionCondition_4 : Prop :=
  ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F), FilterCondition Ω F g

def GenusLogBoundCondition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F],
  2 ≤ genusImpl Ω F → (logBound_13 Ω F).FG ∧ Algebra.trdeg ℂ (logBound_13 Ω F) ≤ (3 * genusImpl Ω F - 3 : ℕ)

end Arithmetic.FunctionFieldCurves
