import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.AffinePatches.PassKill

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.B
open EqVanishingIdealSingletonOfIsTheory

theorem charZeroAlgebraMapMap_3 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_34 := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω boundedDegreePolynomial _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.smoothHypersurfaces k L).2.2 E).2 p τ δ boundedDegreePolynomial.basis boundedDegreePolynomial.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have g0Impl : ∀ j, aeval z (G' j) = 0 := fun j => (pa.specIdentity.2 _ _ (pa.evalEqZero_3.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → AddSubmonoidSubmoduleCarrier N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.specIdentity.1, on _ G' g0Impl⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.specIdentity.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, submoduleInProof_51, hT⟩ := evalEqZero_111 (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, submoduleInProof_51, fun A _ _ _ G₁ P₁ _ _ hTMembership _ _ _ hDLeG ePImpl _ φ => ?_⟩
  subst hDLeG ePImpl
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, hTMembership h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [GenData.toAffinePoint, GenData.mvPolynomialEqAeval, toAffinePoint, aeval_def, eval₂_map] at g0Impl h0 hω hw
  have z0 := on _ G₁ g0Impl
  have powEqMul : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := EqVanishingIdealSingletonOfIsTheory.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (differentialEqAevalAeval _ (D (.inr u)) (powEqMul u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((evalIdentity_288 P₁ β _ (fun u => D (.inr u)) powEqMul z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ProjectiveVarieties.B
