import P.BombieriLangHeights.GeneralTypeModels.LogLiftConditionLift

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial V.EffectiveForm Hyperbolic Brody LogLiftCondition

theorem hcaseExfalso : LogLiftCondition := by
  intro logHeightInProof_12 hPG hcaseInProof G hPW g M E hMg hE F _ _ σ θ hθ y hy hcaseImpl
  rcases aevalEqSearchHeights logHeightInProof_12 hPW hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, polynomialCondition_13, mulNonneg_18, hclImpl, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, mulNonneg_18⟩ := mulNonneg_18
  let hCoeffIdentity_6 : k := ⟨σ θ, hk⟩
  have hclos : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ zerosAt (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (mvPolynomialInProof_295 hCoeffIdentity_6 P) (mvPolynomialIsHomogeneous_29 hCoeffIdentity_6 ha.1) (by rw [aevalEqValue]; exact mulNonneg_18 P hP)
    rw [aevalEqValue] at h1
    exact h1
  refine hgen ?_
  rcases hcaseImpl with intermediateFieldInProof_132 | ⟨s, a, h, hform, hvalImpl, housePhase⟩
  · exact hcaseInProof k (M + 1) _ η b intermediateFieldInProof_132 polynomialCondition_13 hclos
  · refine hPG k (M + 1) _ {x | value (σ θ) x h = 0} η b a (mvPolynomialInProof_295 hCoeffIdentity_6 h) housePhase polynomialCondition_13 hclos
      (mvPolynomialIsHomogeneous_29 hCoeffIdentity_6 hform.1) (fun x hx => by rw [aevalEqValue]; exact hx) fun h0 => hvalImpl ?_
    have h1 := hclImpl a (mvPolynomialInProof_295 hCoeffIdentity_6 h) (mvPolynomialIsHomogeneous_29 hCoeffIdentity_6 hform.1) h0
    rw [aevalEqValue] at h1
    refine (map_eq_zero σ).mp ((aevalEqEval_3 σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end Arithmetic.ProjectiveHeights
