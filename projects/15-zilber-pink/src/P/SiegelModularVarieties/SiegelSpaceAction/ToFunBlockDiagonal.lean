import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma blockDiagonalIdentity_10 (Hp : p → p → MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ) (J : matrixSymplecticGroup g ℝ) :
    matrixMvPolynomial_6 (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => matrixMvPolynomial_6 Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [matrixMvPolynomial_6, blockDiagonal_apply]
  · simp [matrixMvPolynomial_6, blockDiagonal_apply, h]

private lemma matrixEqBlockDiagonal_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    matrixInProof_35 ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => matrixInProof_35 ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [matrixInProof_35, blockDiagonal_apply]
  · simp [matrixInProof_35, blockDiagonal_apply, h]

private lemma blockDiagonalEqKroneckerMap (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem toFunBlockDiagonal : BlockDiagonalMatrixCondition := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            matrixInProof_114 := { toFun := fun a => blockDiagonal fun _ : q => R.matrixInProof_114 a
                                   map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                                   map_smul' := fun c a => by
                                     simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.matrixInProof_114 a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, aevalEqPolynomial := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v hvImpl
    rw [blockDiagonalIdentity_10, blockDiagonalEqKroneckerMap]
    exact (R.pos v hvImpl).kronecker PosDef.one
  · intro γ v hvImpl
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [blockDiagonalIdentity_10, blockDiagonalIdentity_10, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v hvImpl]
  · intro v hvImpl w
    simp only [blockDiagonalIdentity_10, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matrixEqBlockDiagonal_2, ← blockDiagonal_mul, R.aevalEqPolynomial v hvImpl w]

end SiegelModularVarieties.SequenceOfBlowupsCondition
