module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace KroneckerWordTheory
variable {A : Type} [CommRing A] {μ ι κ : Type}

def finInf (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem finInfEqAdd {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * finInf A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩] <;> simp_all [finInf, Fin.ext_iff]

theorem finInfEqCoeff {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r :
    Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (finInf A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← ValInjValAddNatTheory.coeffEqF_2 hf,
    ← ValInjValAddNatTheory.coeffEqF_2 hf']
  rw [Finset.sum_mul_sum, finsetSum_coeff, Matrix.mul_apply,
      Fintype.sum_prod_type]; simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  simp only [finInf, Matrix.kroneckerMap_apply, ht, ht']; split_ifs <;> ring_nf

theorem finInfIdentity_2 {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree
    + d' < e')
    (n : ℕ) : finInf A e e' n * polyMulMatrix q (d + 1) e ⊗ₖ polyMulMatrix q' (d' + 1) e' =
      polyMulMatrix (q * q') (d + d' + 1) n * finInf A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  have deg {p : A[X]} {c e : ℕ} (k : Fin (c + 1)) (h : p.natDegree + c < e) :
      (p * X ^ (k : ℕ)).degree < ((e : ℕ) : WithBot ℕ) :=
    (ValInjValAddNatTheory.degreeLtAdd le_rfl (ValInjValAddNatTheory.degreeLtE_3 k)).trans_le
      (by exact_mod_cast (show c + 1 + p.natDegree ≤ e by omega))
  rw [finInfEqAdd _ _ _ _ (by omega),
    finInfEqCoeff _ _ _ _ _ (deg i hq) (deg j hq') (fun _ => rfl) (fun _ => rfl)]
  simp only [polyMulMatrix, pow_add]; ring_nf

theorem finInfEqMatrix (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    finInf A (d + 1) (d' + 1) (d + d' + 1) * symPowMatrix g (d + 1) ⊗ₖ symPowMatrix g (d' + 1) =
      symPowMatrix g (d + d' + 1) * finInf A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [finInfEqAdd _ _ _ _ (by omega), finInfEqCoeff _ _ _ _ _
      (ValInjValAddNatTheory.matrixMatrixLtE g i)
    (ValInjValAddNatTheory.matrixMatrixLtE g j) (fun _ => rfl) (fun _ => rfl)]
  simp only [symPowMatrix]
  rw [show d + d' + 1 - 1 - (i + j : ℕ) = (d + 1 - 1 - i) + (d' + 1 - 1 - j) by omega]
  congr 1; ring_nf

theorem finInfEqSel (p : A × A) (d d' : ℕ) :
    monomialRow p (d + d' + 1) * finInf A (d + 1) (d' + 1) (d + d' + 1) =
      selImpl A (fun _ : Unit => ((), ())) * monomialRow p (d + 1) ⊗ₖ monomialRow p (d' + 1) := by
  ext r ⟨i, j⟩
  rw [finInfEqAdd _ _ _ _ (by omega)]; simp [Matrix.mul_apply, selImpl, monomialRow,
      Matrix.kroneckerMap_apply]
  rw [show d + d' - (i + j : ℕ) = (d - i) + (d' - j) by omega]; ring_nf

end KroneckerWordTheory
end BinaryForms
end ArithmeticProofFramework
