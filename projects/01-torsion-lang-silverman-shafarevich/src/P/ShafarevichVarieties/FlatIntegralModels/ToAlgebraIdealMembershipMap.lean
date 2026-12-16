import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.RangeEqIdeal
set_option autoImplicit false

namespace ProjectiveVarieties.W
open MvPolynomial IsLocalRing SmoothHypersurfaces.EffectiveFormImpl

theorem toAlgebraIdealMembershipMap : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → IsLocalRingIdealCondition := by
  intro _ _ N A B _ _ _ ι I S ξ hI h0 h i
  let _ := ι.toAlgebra
  obtain ⟨n, hn⟩ := IdealMvPolynomialCondition_2.idealMembership (Ideal.span (((I : Set (AddSubmonoidSubmoduleCarrier N A)) ∪ X '' S) ∪ C '' (maximalIdeal A : Set A)))
    (fun a u => Ideal.subset_span (Or.inr ⟨a, u, rfl⟩)) fun k _ φ x u => by_contra fun x0 => by
      obtain ⟨j, m, e⟩ := h k φ x ⟨x0, fun f v => u f (Ideal.subset_span (Or.inl (Or.inl v)))⟩
      exact e ((eval₂_X _ x j).symm.trans (u _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, m, rfl⟩)))))
  refine IdealMvPolynomialCondition_2.rangeEqIdeal I S ξ (fun f u m => h0 _ (hI f u m)) hn _ (fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩))
    (fun j m => Subring.subset_closure (Or.inr ⟨j, m, rfl⟩)) (fun z m => ?_) i
  refine (Subring.closure_le (t := (eval₂Hom ι ξ).range)).2 ?_ m
  rintro _ (⟨a, rfl⟩ | ⟨j, -, rfl⟩)
  exacts [⟨C a, eval₂_C ι ξ a⟩, ⟨X j, eval₂_X ι ξ j⟩]

end ProjectiveVarieties.W
