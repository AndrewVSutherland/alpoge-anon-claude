import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition2
import P.EffectiveAbelianVarieties.ComplexTori.AllData

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem hasFDerivAtIdentity_2 {K : snocLast} (X : OverSpecGrpGaloisData K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ Pt X σ), OpensSurjSurjectiveData (U := U) t u := by
  obtain ⟨c⟩ := AllData.dimImp K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end ExplicitAbelianVarieties
