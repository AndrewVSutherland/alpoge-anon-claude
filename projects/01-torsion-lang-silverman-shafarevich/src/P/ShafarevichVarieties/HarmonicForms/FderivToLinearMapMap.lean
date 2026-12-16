import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull
import P.ShafarevichVarieties.HarmonicForms.ContDiffAtEqFderiv

set_option autoImplicit false
noncomputable section
open Complex
namespace ProjectiveVarieties.Hodge

theorem fderivToLinearMapMap : ContinuousLinearMapContDiffCondition → SingleCondition → ContDiffAtCondition_2 → ContDiffAtFderivCondition := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.contDiffAtInProof f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact AlgebraicNumbersCondition.contDiffAtEqFderiv_2 D G.e G.Γ G.degreeEqMonomial G.cyc G.hEqInProof_13 G.hMulIdentity_3 (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end ProjectiveVarieties.Hodge
