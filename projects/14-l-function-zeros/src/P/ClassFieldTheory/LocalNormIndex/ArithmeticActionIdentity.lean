import Mathlib
import P.ClassFieldTheory.LocalNormIndex.ArithmeticAction

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem arithmeticActionIdentity_27 (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    arithmeticActionImpl K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [arithmeticActionImpl, Algebra.TensorProduct.map_tmul]

theorem arithmeticActionEqEval (x : F ⊗[K] M) : arithmeticActionImpl K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [arithmeticActionIdentity_27]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem arithmeticActionIdentity (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    arithmeticActionImpl K M F (τ * τ') x = arithmeticActionImpl K M F τ (arithmeticActionImpl K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [arithmeticActionIdentity_27, arithmeticActionIdentity_27, arithmeticActionIdentity_27, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem arithmeticActionEqAlgebraMap (τ : M ≃ₐ[K] M) (c : F) :
    arithmeticActionImpl K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (arithmeticActionImpl K M F τ).commutes c

theorem mulIdentity_646 (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    unitsArithmeticAction K M F (τ * τ') x = unitsArithmeticAction K M F τ (unitsArithmeticAction K M F τ' x) := by
  exact Units.ext (arithmeticActionIdentity τ τ' (x : F ⊗[K] M))

theorem arithmeticActionIdentity_30 (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    arithmeticActionImpl K M F (τ ^ i) x = (arithmeticActionImpl K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, arithmeticActionEqEval, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, arithmeticActionIdentity, ih, Function.iterate_succ_apply]

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
