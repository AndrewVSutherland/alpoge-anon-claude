module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.GoodReduction

@[expose] public section

namespace Corollaries

open MvPolynomial FormMvPolynomialHomogeneousFormData

theorem mvPolynomialSucc_2 : EvalMvPolynomialCondition_3 := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [mvPolynomialInProof_90]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.mvPolynomialInProof_90 i) (f.form e)).symm

end Corollaries
