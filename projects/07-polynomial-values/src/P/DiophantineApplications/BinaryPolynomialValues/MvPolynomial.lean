module
public import P.DiophantineApplications.BinaryPolynomialValues.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace CSubSumFintypeTheory
open MvPolynomial

variable {K : Type*} [Field K]

def mvPolynomialInProof_435 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def mvPolynomialInProof_605 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem mvPolynomialEqG_3 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_435 α α' b b' (mvPolynomialInProof_605 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (mvPolynomialInProof_435 α α' b b').comp (mvPolynomialInProof_605 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [mvPolynomialInProof_435, mvPolynomialInProof_605]
      linear_combination X 0 * hinv
    · simp [mvPolynomialInProof_435, mvPolynomialInProof_605]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem mvPolynomialEqG_2 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_605 α α' b b' (mvPolynomialInProof_435 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (mvPolynomialInProof_605 α α' b b').comp (mvPolynomialInProof_435 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [mvPolynomialInProof_435, mvPolynomialInProof_605]
      linear_combination (X 0 + C b) * hinv
    · simp [mvPolynomialInProof_435, mvPolynomialInProof_605]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem mvPolynomialIdentity_307 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_435 α α' b b' (shift b b' G) = mvPolynomialInProof_435 α α' 0 0 G := by
  have key : (mvPolynomialInProof_435 α α' b b').comp (shift b b') = mvPolynomialInProof_435 α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [mvPolynomialInProof_435, shift]
  exact congrArg (fun φ => φ G) key

theorem mvPolynomialIdentity_306 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_435 α α' b b' (rename (Equiv.swap 0 1) G) = mvPolynomialInProof_435 α' α b' b G := by
  simp only [mvPolynomialInProof_435, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem mvPolynomialIdentity_136 {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (mvPolynomialInProof_435 α α' b b' G) = mvPolynomialInProof_435 (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialInProof_435]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [mvPolynomialInProof_435]

end CSubSumFintypeTheory
end Arithmetic.Deduction.BinaryValues
