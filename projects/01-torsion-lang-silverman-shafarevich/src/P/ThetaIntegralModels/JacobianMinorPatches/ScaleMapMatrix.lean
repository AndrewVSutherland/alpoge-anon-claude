module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem algebraMapEqMatrix_3 (π : GenData F B) (E : Fin g → F.carrierInProof_4) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.carrierInProof_2 (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.evalIdentity_15, π.denCoord.hAlgebraMapEqVolume,
    π.matrixIdentity_147, π.hDenCoordIdentity_2]

theorem scaleMapMatrix : ScaleAlgebraMapCondition := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.carrierInProof_2 (E i) j) =
        (2 ^ F.naturalInProof_5 : K) • of fun i j => F.carrierInProof_2 (E i) j := by
      ext i j
      simp [F.hScaleEqPow]
    rw [algebraMapEqMatrix_3 π, map_mul, RingHom.map_det, F.hScaleEqVolume, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.denCoord.fieldEqVolume, π.deriv_eq, π.matrixIdentity_147, π.hDenCoordIdentity_2]
    have h : F.scale.mapMatrix ((of fun i j => F.carrierInProof_2 (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.naturalInProof_5) *
          ((of fun i j => F.carrierInProof_2 (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.hScaleEqPow, F.hScaleEqDeriv]
    rw [map_mul, RingHom.map_det, F.hScaleEqVolume, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end Arithmetic.AbelianHeights.MinorPatches
