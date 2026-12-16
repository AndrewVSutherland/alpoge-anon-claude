module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

namespace CastRingHomSeparableCondition_36

theorem castRingHomIdentity_21 (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have hdegImpl : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, hdegImpl]

theorem resultantNeZero_7 (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := castRingHomIdentity_21 f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end CastRingHomSeparableCondition_36

open CastRingHomSeparableCondition_36 in
theorem existsMulAddMulEqCResultantNat : CastRingHomSeparableCondition_36 := by
  intro f hsep hdegImpl
  refine ⟨resultantNeZero_7 f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
