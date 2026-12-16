import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.Large
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties
theorem largeGenMap : SubringGenCondition → CharZeroIsHomogeneousCondition := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := GMemOfEqOfMemTheory.largeImpl (I := gen G) (S := inrBound (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := GMemOfEqOfMemTheory.natDegreeIdentity (S := inrBound (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end ProjectiveVarieties
