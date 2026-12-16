module
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapCondition

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem algebraMapIdentity_601 (P : DerivDerivationVolumeMinorData B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.polynomialMvPolynomial_7 E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.polynomialMvPolynomial_7 E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.polynomialMvPolynomial_7 E' j k * v k
      = ∑ k, P.polynomialMvPolynomial_7 E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.polynomialMvPolynomial_7 E i k * v k) * ∑ k, P.polynomialMvPolynomial_7 E' j k * P.carrierInProof_2 (E i) k := by
        rw [P.matrixEqSuccAbove]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.sumEqAlgebraMap_2, mul_comm]

private theorem volumeIdentity_13 (P : DerivDerivationVolumeMinorData B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.polynomialMvPolynomial_7 E i k = P.volume * (Matrix.of fun i j => P.carrierInProof_2 (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem fieldDeriv : InjectiveAlgebraMapCondition_2 := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.polynomialMvPolynomial_7 E i k * P.deriv k f := fun E i => by
      rw [P.fieldEqVolume, P.sumEqVolume]
    simpa only [hf] using algebraMapIdentity_601 P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.sumEqAlgebraMap_2] using
      algebraMapIdentity_601 P E E' j (P.carrierInProof_2 e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.hAlgebraMapEqVolume]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.carrierInProof_2 (E i) j
    set A' := Matrix.of fun i j => P.carrierInProof_2 (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.sumEqAlgebraMap_2, volumeIdentity_13, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.hAlgebraMapEqVolume]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end Arithmetic.AbelianHeights.MinorPatches
