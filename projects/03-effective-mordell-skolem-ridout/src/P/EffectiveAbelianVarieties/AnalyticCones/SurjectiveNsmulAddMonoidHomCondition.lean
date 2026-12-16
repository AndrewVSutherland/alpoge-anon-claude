import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace AllData

open NumberField IsDedekindDomain AlgebraicNumberSetting Height

def SurjectiveNsmulAddMonoidHomCondition : Prop :=
  ∀ (K : snocLast) (A : OverSpecGrpGaloisData K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus A) n).ker = n ^ (2 * dim A)

end AllData
