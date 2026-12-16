import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisCondition
import P.NumberFieldAbc.NumberFieldGaussianGeometry.Matrix2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

abbrev ComputableIrreducibleCondition (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def matrixFinrank_3 (ι : Type) : Matrix (ι × ComputableIrreducibleCondition F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def matrixFinrank_4 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × ComputableIrreducibleCondition F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def matrixInProof_198 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × ComputableIrreducibleCondition F) (ι × ComputableIrreducibleCondition F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem reprIdentity_21 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprIdentity_17 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprIdentity_24 (x : 𝓞 F) (p : ComputableIrreducibleCondition F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprIdentity_23 (x : 𝓞 F) (p : ComputableIrreducibleCondition F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem reprIdentity_12 (v : 𝓞 F × 𝓞 F) (p : ComputableIrreducibleCondition F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [reprIdentity_24, reprIdentity_23, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem reprIdentity_9 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : ComputableIrreducibleCondition F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem matrixFinrankEqOne [DecidableEq ι] : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      reprIdentity_21, reprIdentity_17, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem matrixFinrankEqOne_2 [DecidableEq ι] : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    reprIdentity_12, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem matrixFinrankEqMatrix (t : Matrix κ ι (𝓞 F)) :
    matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardIdentity ω t) 0 0 (funcGtCardIdentity ω t) = matrixInProof_198 e t * matrixFinrank_3 ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [matrixFinrank_3, matrixInProof_198, funcGtCardIdentity, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, reprIdentity_24, reprIdentity_23, reprIdentity_9, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem matrixIdentity_192 (t : Matrix κ ι ℤ) : funcGtCardIdentity ω (intMatrixCast (𝓞 F) t) = matrixInProof_109 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [funcGtCardIdentity, intMatrixCast, matrixInProof_109, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem matrixIdentity_228 (t : Matrix κ ι ℤ) : matrixInProof_198 e (intMatrixCast (𝓞 F) t) = matrixInProof_109 (ComputableIrreducibleCondition F) t := by
  ext k i
  simp only [matrixInProof_198, intMatrixCast, matrixInProof_109, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem injectiveMatrix_18 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixInProof_198 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : matrixInProof_198 e g = matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardIdentity ω g) 0 0 (funcGtCardIdentity ω g) *
      matrixFinrank_4 ω e ι := by
    rw [matrixFinrankEqMatrix, Matrix.mul_assoc, matrixFinrankEqOne_2, Matrix.mul_one]
  have hR : Function.Injective (funcGtCardIdentity ω g).mulVec := StableProdCongrApplyTheory.injectiveMatrix_16 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (funcGtCardIdentity ω g) 0 0 (funcGtCardIdentity ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (matrixFinrank_3 ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne] using congrArg (matrixFinrank_4 ω e κ).mulVec h
  have hC' : Function.Injective (matrixFinrank_4 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne_2] using congrArg (matrixFinrank_3 ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem matrixExp (he : ReprExpCondition e) (t : Matrix κ ι (𝓞 F)) (k : κ × ComputableIrreducibleCondition F) (i : ι × ComputableIrreducibleCondition F) :
    |(matrixInProof_198 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
