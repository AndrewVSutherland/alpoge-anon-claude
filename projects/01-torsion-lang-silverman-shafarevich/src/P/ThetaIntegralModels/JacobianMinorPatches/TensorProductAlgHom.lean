module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.MvPolynomialRingHom

@[expose] public section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem tensorProductEqMul {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (chartInProof B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, chartMembership y a c⟩ : chartImpl B y c)) =
      ((unitsTensorProduct B T hy o c)⁻¹ * unitsTensorProduct B T hy o a : (T ⊗[B] submoduleLeSum B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, unitsTensorProduct, unitsTensorProduct, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [chartInProof, valInvSubtype, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem tensorProductIdentity_3 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (chartInProof B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, chartMembership y a o⟩ : chartImpl B y o)) = unitsTensorProduct B T hy o a := by
  rfl

theorem tensorProductAlgHom_2 : ArithmeticAbelianHeightsCondition_336 := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (chartInProof B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [tensorProductIdentity_3 hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, chartMembership y a c⟩ : chartImpl B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [tensorProductEqMul hy o c, Units.val_mul]
      rw [aevalEqAlgebraMap_3 hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (evalEqZero_4 B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end Arithmetic.AbelianHeights.MinorPatches
