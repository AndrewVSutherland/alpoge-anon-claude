module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.RationalPointApproximation.FamilyOperations.PtIdentity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.PowLeftInjInjectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem ptIdentity {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt pt' : ℤ × ℤ} (hptImpl : GcdCondition ν pt) (hpt' : GcdCondition ν pt') (t : ℝ≥0) (R : ℕ) (z : Fin k → FamImpl w Γ)
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius ((aevalEqAlgebraMap hν pt t R z).Y X) = radius ((aevalEqAlgebraMap hν pt' t R z).Y X) := by
  change radius (relationsInProof hν pt t R z X) = radius (relationsInProof hν pt' t R z X)
  simp only [relationsInProof]
  rw [valuationIdentity_3, valuationIdentity_3, ptIdentity_2 hν hptImpl hpt' t R z X]

end ArtinLSeries.BoxShearEstimates.PowLeftInjInjectiveTheory
