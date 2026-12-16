import Mathlib
import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial

abbrev subringInProof_4 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]
def hP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end HyperbolicUniformPointsCondition

end Arithmetic.D

end

noncomputable section
namespace Arithmetic.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def CoeffIsWeightedHomogeneousCondition_2 (a : ℕ) (n : ℤ) (u : (subringInProof_4 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace CoeffIsWeightedHomogeneousCondition_2
variable {a : ℕ}

private theorem ringHomIffBind (m : ℤ) (p : subringInProof_4 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem aevalIff (n : ℤ) : CoeffIsWeightedHomogeneousCondition_2 a n (0 : (subringInProof_4 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (subringInProof_4 K)[X]} (hu : CoeffIsWeightedHomogeneousCondition_2 a n u) (hvImpl : CoeffIsWeightedHomogeneousCondition_2 a m v) :
    CoeffIsWeightedHomogeneousCondition_2 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← ringHomIffBind]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [ringHomIffBind, he]
  exact (hu x.1).mul (hvImpl x.2)

end CoeffIsWeightedHomogeneousCondition_2

end Weight

end Arithmetic.D

end
