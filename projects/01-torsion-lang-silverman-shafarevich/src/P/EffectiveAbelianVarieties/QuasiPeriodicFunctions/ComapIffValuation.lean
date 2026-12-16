import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

open AlgebraicNumberSetting AllData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K F M M' : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev comapIffValuation (A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K) : OverSpecGrpGaloisData K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {l r : ℕ} [Fact l.Prime]
end ThetaConstants.repEqZero

end
