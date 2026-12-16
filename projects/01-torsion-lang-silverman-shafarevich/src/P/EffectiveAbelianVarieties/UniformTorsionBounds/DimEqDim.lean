import P.EffectiveAbelianVarieties.UniformTorsionBounds.Field
import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P
open ThetaConstants.repEqZero SiegelOptimalBounds

theorem dimEqDim (torsionPoints_4 : EvalDetLogCondition) : ElimInrFrameCondition_8 := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ factorialBoundIdentity l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, b⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim (avImpl A)) (comapIffValuation (avImpl A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, natDegreeEqQ, -⟩ := matrixIdentity_63 (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim (avImpl A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := TransposeMulSingleOneDotProductTheory.field (A := comapIffValuation (avImpl A)) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim (avImpl A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (integralBoundEqMin factorialBoundIdentity (Le.mul (Le.primrecGtFactorial (Le.pow Le.ackBound (Le.mul Le.ackBound (Le.subInProof_2 l))))
    Le.ackBound))), m, fun k' le r hr => ?_⟩
  have x := F.parameterExp
  refine TransposeMulSingleOneDotProductTheory.sMemEval (A := comapIffValuation (avImpl A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) torsionPoints_4 z (Φ.L.comapSubmodule r)
    ⟨by have := F.periodComplex.1; rw [← hj] at this; exact this, F.periodComplex.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => ExplicitAbelianVarieties.matrixMatrix_6 (A := comapIffValuation (avImpl A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(overSpec (r σ)).1, (overSpec (r σ)).2⟩) hr (fun σ => natDegreeEqQ _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.complexCarrier (overSpec (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end TorsionPoints.P
