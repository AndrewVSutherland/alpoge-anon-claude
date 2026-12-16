module
public import P.BinaryFormInterpolation.RationalMapPullbacks.Coeff
public import P.BinaryFormInterpolation.RationalMapPullbacks.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
open ArithmeticProofFramework Polynomial
open ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory (supportCoeff_4 reflectMul_2 univEqSum supportCoeffLeSum reflectEqSupportCoeff coeffIdentity_15 coeffIdentity_12 natDegreeLeJ natDegreeLeSum reflectIdentity reflectEqPow reflectEqProd isCoprimeInProof notNatDegreeLeOfDvdCNeZero dEqZero_2)

section MonotoneColCondition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ)
  (e : ℕ)

def reflectMul (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def matrixInProof_142 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (subInProof_47 E s * X ^ (j : ℕ)).coeff r)
    (fun p => (supportCoeff_4 s e (reflectMul E) p).coeff r) c

theorem reflectMulIdentity : subInProof_47 E s = ∏ v, natDegreeLinearLe (reflectMul E v 0) ^ s v := rfl

theorem matrixEqSupportMonomial_2 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    matrixInProof_142 E s e r (Sum.inl j) = BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v) r j := rfl

theorem matrixEqSupportCoeff (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    matrixInProof_142 E s e r (Sum.inr p) = (supportCoeff_4 s e (reflectMul E) p).coeff r := rfl

theorem arithmeticActionIdentity_29 (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    arithmeticAction h.W.M.W (matrixInProof_142 E s e) x =
      arithmeticAction h.W.M.W (BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, coeffInProof (e + ∑ v, s v) (supportCoeff_4 s e (reflectMul E) p) (x (Sum.inr p)) := by
  funext r
  simp only [arithmeticActionEqSum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, coeffInProof, matrixEqSupportMonomial_2, matrixEqSupportCoeff]

end MonotoneColCondition

end ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
