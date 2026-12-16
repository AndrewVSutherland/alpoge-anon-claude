import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.FlatMap

open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework SubmoduleSystem

section flatInProof_17
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrixIdentity_281 (t : Matrix κ ι R) : matrixInProof_109 n t = matrixInProof_307 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixInProof_109, matrixInProof_307, h]
  · simp [matrixInProof_109, matrixInProof_307, h, Ne.symm h]

omit [Fintype n] in
theorem matrixIdentity_724 (t : Matrix κ ι R) :
    matrixInProof_307 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [matrixInProof_307, Matrix.kroneckerMap_apply]
  · simp [matrixInProof_307, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem matrixIdentity_793 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    matrixInProof_307 n (s * t) = matrixInProof_307 n s * matrixInProof_307 n t := by
  rw [matrixIdentity_724, matrixIdentity_724, matrixIdentity_724, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem matrixEqOne_81 [DecidableEq ι] : matrixInProof_307 n (1 : Matrix ι ι R) = 1 := by
  rw [matrixIdentity_724, Matrix.one_kronecker_one]

theorem matrixEqOne_47 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    matrixInProof_307 n s * matrixInProof_307 n t = 1 := by
  rw [← matrixIdentity_793, h, matrixEqOne_81]
end flatInProof_17

section Flat
variable {R : Type} [CommRing R] {M : SubmoduleSystem R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def subInProof_106 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.existsSubalgebraAlgebraicIndependent n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem flatIdentity_9 (U : M.Sub Unit) : flat ((subInProof_106 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => flatIffElim.trans <| (Sub.aevalMemSubmodule_3 (M := M.existsSubalgebraAlgebraicIndependent n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flatIff (B := U.pow (Unit × n))).trans Sub.aevalMemSubmodule_3).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.aevalMemSubmodule_3.symm

theorem flatIdentity_4 (A : (M.existsSubalgebraAlgebraicIndependent n).Sub ι) (B : (M.existsSubalgebraAlgebraicIndependent n).Sub κ) :
    flat (A.directSum B) = ((flat A).directSum (flat B)).comap (selImpl R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => flatIffElim.trans <| (Sub.directSumSubmodulesIffInl (M := M.existsSubalgebraAlgebraicIndependent n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.comapSubmoduleIff_2.trans Sub.directSumSubmodulesIffInl)

omit [Fintype ι] in
theorem selEqOne [DecidableEq ι] (e : κ ≃ ι) : selImpl R e.symm * selImpl R e = 1 := by
  rw [selIdentity, e.self_comp_symm, oneIdentity_6]
end Flat

end Arithmetic.AllDegreesForm
