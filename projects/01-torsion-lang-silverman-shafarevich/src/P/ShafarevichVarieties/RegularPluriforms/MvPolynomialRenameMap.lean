import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.MemFinsuppAntidiagIsHomogeneous

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.B

theorem mvPolynomialRenameMap : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := MvPolynomialAlgebraicNumbers.rangeEqIdeal o.toCramerGeneratesSolutionsGlobalData.toInrGtFlowData N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → AddSubmonoidSubmoduleCarrier N A) (w : MvPolynomialAlgebraicNumbers.U J N d), mvPolynomialInProof_133 G (rename (fun u => (u.1, u.2.1)) w) = MvPolynomialAlgebraicNumbers.aevalIdentity_2 d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end ProjectiveVarieties.B
