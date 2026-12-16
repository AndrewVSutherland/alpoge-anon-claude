import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
import P.ShafarevichVarieties.ModuliHyperbolicity.AevalEqPolynomial
set_option autoImplicit false

namespace SmoothHypersurfaces.Hodge

theorem isOpenMapInProof : AddSubmonoidCoeffCondition → MatrixMvPolynomialCondition_7 → MatrixAddSubmonoidCondition := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, idealIdentity⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : addSubmonoidInProof n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨CardBallCondition.analyticAtGtPolynomial hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, CardBallCondition.mvPolynomialIffHyperfilter hs' hg h⟩,
    fun g Y Φ η t₀ h v => CardBallCondition.aevalEqPolynomial hs' g Y h v ((idealIdentity Φ t₀ h).2.2 η v).1⟩

end SmoothHypersurfaces.Hodge
