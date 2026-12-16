module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace CastRingHomSeparableCondition_34

theorem cNeAlgebraMap (p : ℚ[X]) :
    ∃ (N : ℤ) (q : ℤ[X]), N ≠ 0 ∧ q.map (Int.castRingHom ℚ) = C (N : ℚ) * p := by
  obtain ⟨b, hbMImpl, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,
    mem_nonZeroDivisors_iff_ne_zero.mp hbMImpl, ?_⟩
  rw [← algebraMap_int_eq, hb, zsmul_eq_mul, ← C_eq_intCast]

end CastRingHomSeparableCondition_34

theorem haHb : CastRingHomSeparableCondition_34 := by
  intro f hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨N₁, a', hN₁, ha'⟩ := CastRingHomSeparableCondition_34.cNeAlgebraMap a
  obtain ⟨N₂, b', hN₂, hb'⟩ := CastRingHomSeparableCondition_34.cNeAlgebraMap b
  refine ⟨C N₂ * a', C N₁ * b', N₁ * N₂, mul_ne_zero hN₁ hN₂, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, ← Polynomial.derivative_map, ha', hb']
  simp only [Int.coe_castRingHom, Int.cast_mul]
  calc C (N₂ : ℚ) * (C (N₁ : ℚ) * a) * f.map (Int.castRingHom ℚ)
        + C (N₁ : ℚ) * (C (N₂ : ℚ) * b) * derivative (f.map (Int.castRingHom ℚ))
      = C ((N₁ : ℚ) * N₂) * (a * f.map (Int.castRingHom ℚ) + b * derivative (f.map (Int.castRingHom ℚ))) := by
        rw [C_mul]; ring
    _ = C ((N₁ : ℚ) * N₂) := by rw [hab, mul_one]

end Arithmetic.PolynomialAbcCorollaries
