import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.AevalCoeTranscendentalXTheory

open Polynomial IntermediateField

variable {k F k' : Type} [Field k] [Field F] [Algebra k F] [Field k']

theorem letIInProof_47 (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (adjoin k {x}) F) :
    letI := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
    Algebra.IsAlgebraic k[X] F := by
  let _ := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  set K0 := adjoin k {x}
  let x0 : K0 := ⟨x, mem_adjoin_simple_self k x⟩
  let _ : Algebra k[X] K0 := (aeval x0 : k[X] →ₐ[k] K0).toRingHom.toAlgebra
  have hT : IsScalarTower k[X] K0 F := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval x p = ((aeval x0 p : K0) : F)
    rw [← Subalgebra.aeval_coe]
  have : Algebra.IsAlgebraic k[X] K0 := ⟨fun y => by
    obtain ⟨r, s, hy⟩ := (mem_adjoin_simple_iff k (y : F)).1 y.2
    by_cases hs : s = 0
    · have : y = 0 := by
        apply Subtype.ext
        simp [hy, hs]
      rw [this]
      exact isAlgebraic_zero
    · have hs' : aeval x s ≠ 0 := fun h => hx ⟨s, hs, h⟩
      refine ⟨C s * X - C r, fun h => hs ?_, ?_⟩
      · simpa using congrArg (Polynomial.coeff · 1) h
      · apply Subtype.ext
        change ((aeval y (C s * X - C r) : K0) : F) = 0
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        have e : ∀ p : k[X], ((algebraMap k[X] K0 p : K0) : F) = aeval x p := fun p => by
          exact (IsScalarTower.algebraMap_apply k[X] K0 F p).symm
        push_cast [e]
        rw [hy, mul_div_cancel₀ _ hs', sub_self]⟩
  exact Algebra.IsAlgebraic.trans k[X] K0 F

variable (k')

abbrev AlgebraicClosureRatFuncCarrier : Type := AlgebraicClosure (RatFunc k')

def algebraMapRatFunc_5 : AlgebraicClosureRatFuncCarrier k' := algebraMap (RatFunc k') (AlgebraicClosureRatFuncCarrier k') RatFunc.X

theorem transcendentalInProof_46 : Transcendental k' (algebraMapRatFunc_5 k') := by
  rw [algebraMapRatFunc_5, transcendental_algebraMap_iff (algebraMap (RatFunc k') (AlgebraicClosureRatFuncCarrier k')).injective]
  exact RatFunc.transcendental_X

variable {k'}

def evalRingHomInProof_3 (i : k →+* k') : k[X] →+* AlgebraicClosureRatFuncCarrier k' :=
  eval₂RingHom ((algebraMap k' (AlgebraicClosureRatFuncCarrier k')).comp i) (algebraMapRatFunc_5 k')

theorem injectiveInProof_243 (i : k →+* k') : Function.Injective (evalRingHomInProof_3 i) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : aeval (algebraMapRatFunc_5 k') (p.map i) = 0 := by
    rw [aeval_def, eval₂_map]
    exact hp
  by_contra hp0
  exact transcendentalInProof_46 k' ⟨p.map i, fun h0 => hp0 (Polynomial.map_injective i i.injective
    (by rw [h0, Polynomial.map_zero])), h⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli.AevalCoeTranscendentalXTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Polynomial IntermediateField AevalCoeTranscendentalXTheory

theorem infinitePlaceEmbeddingIdentity : ArithmeticCondition_88 := by
  intro _ k F _ _ _ hC k' _ _ i
  obtain ⟨x, hx, hfin⟩ := hC.heightOneSpectrumEqAsIdeal
  let _ := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  let _ : Algebra k[X] (AlgebraicClosureRatFuncCarrier k') := (evalRingHomInProof_3 i).toAlgebra
  have := letIInProof_47 x hx hfin
  have : Module.IsTorsionFree k[X] F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((transcendental_iff_injective).mp hx)
  have : Module.IsTorsionFree k[X] (AlgebraicClosureRatFuncCarrier k') :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (injectiveInProof_243 i)
  let j : F →ₐ[k[X]] AlgebraicClosureRatFuncCarrier k' := IsAlgClosed.lift
  have hj : ∀ p : k[X], j (aeval x p) = evalRingHomInProof_3 i p := fun p => j.commutes p
  let F' := adjoin k' (Set.range j)
  let j' : F →+* F' := (j : F →+* AlgebraicClosureRatFuncCarrier k').codRestrict F'.toSubfield
    fun f => subset_adjoin k' _ ⟨f, rfl⟩
  refine ⟨F', inferInstance, inferInstance, j', ⟨fun a => ?_, ?_, ⟨x, ?_⟩⟩⟩
  · apply Subtype.ext
    change j (algebraMap k F a) = algebraMap k' (AlgebraicClosureRatFuncCarrier k') (i a)
    rw [← aeval_C x a, hj]
    simp [evalRingHomInProof_3]
  · have hm := adjoin_map k' (Set.range j') F'.val
    have hr : F'.val '' Set.range j' = Set.range j := by
      ext y
      simp [j']
    rw [hr] at hm
    rw [eq_top_iff]
    intro y _
    have hy : (y : AlgebraicClosureRatFuncCarrier k') ∈ (adjoin k' (Set.range j')).map F'.val := by
      rw [hm]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [show z = y from Subtype.ext hzy] at hz
  · rw [← transcendental_algebraMap_iff (algebraMap F' (AlgebraicClosureRatFuncCarrier k')).injective]
    change Transcendental k' (j x)
    rw [← aeval_X (R := k) x, hj]
    simpa [evalRingHomInProof_3] using transcendentalInProof_46 k'

end Arithmetic.FunctionFieldCurves.FieldOfModuli
