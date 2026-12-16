module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Closed

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open MvPolynomial

def matrixAeval_2 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (pointSubmodule : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (pointSubmodule l)).det

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
