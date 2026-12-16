import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
import P.ShafarevichVarieties.GoodReductionOfForms.AlgebraMapResidueFieldEqZeroFinsuppAntidiag

namespace SmoothHypersurfaces
open MvPolynomial submoduleMatrix_10

theorem mvPolynomialMonomial_3 : SmoothHypersurfacesCondition := by
  intro n d
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (finsuppAntidiagUniv n d) ℤ), U = ∑ α : finsuppAntidiagUniv n d, monomial α.1 (X α) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by rw [hU]; exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (zModIff.1 α.2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MvPolynomial (finsuppAntidiagUniv n d) ℤ →+* MvPolynomial (FilterExpCondition_2 n) ℤ, ∀ α, ρ (X α) = X α.1 := ⟨(rename Subtype.val).toRingHom, fun α => rename_X _ α⟩
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map ((val F).comp ρ) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, hU, map_sum]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun α _ => ?_) ((zMemRange (e := d) hF).trans (if_pos rfl)))
    rw [map_monomial, RingHom.comp_apply, hρ, val, eval₂Hom_X']
  obtain ⟨s, N, φ, G, h1, h2⟩ := elim (U := fun j => pderiv j U) fun j => hom.pderiv
  refine ⟨⟨s, N, fun l => ρ (φ l), fun l i j => map ρ (G l i j), fun A _ F hF l i => ?_, fun L _ F h0 hF smImpl => h2 L ((val F).comp ρ) fun i => ?_⟩⟩
  · have := congrArg (map ((val F).comp ρ)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    simp only [map_map]
    exact this.symm
  · simp only [e L F hF]
    exact idealMembership h0 hF i fun k _ ψ a b => congrFun (smImpl k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i

end SmoothHypersurfaces
