import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap2

set_option autoImplicit false
namespace ProjectiveVarieties.B
theorem charZeroCharZeroOfInjectiveAlgebra_30 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → IsDomainCharZeroCondition_5 := by
  intro o existsCastSubmatrix pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.hMap_49 N n d 0 0 A E J G hG
  by_cases c : IsHomogeneousGenCondition n d 0 0 (toAffinePoint (algebraMap A E) G) → (inrBound (gen (toAffinePoint (algebraMap E (AlgebraicClosure E)) (toAffinePoint (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, valuationIdentity_7⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, hvImpl⟩ := hasSumTerm.algebraMapGt (hasSumTerm.isHomogeneousOneInl ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) valuationIdentity_7)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, continuousLinearMapInProof, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (existsCastSubmatrix N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (hasSumTerm.notAevalOneNeZero (k R' j continuousLinearMapInProof l).1.1.2 (hvImpl L φ p)).elim
end ProjectiveVarieties.B
