import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

theorem valueEqZero_1028 (l : ModelCondition) (X : Type) [TopologicalSpace X]
    (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (hC : C.MvPolynomialEvalCondition) : C.transcendentalEqFinrank 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have hmodImpl : C.MvPolynomialEvalCondition_3 f := (l.detIdentityZeroLeOne 1 X C hC).1 1
  have hNeInProof : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f hmodImpl hNeInProof
  have hfunImpl : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [hfunImpl] at h

theorem topIdentityLeRfl : ModelConditionCondition_52 := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, shrinkInProof⟩ := l.topIdentity X C hC
  have h1 := hE X C k β e σ r B m hC shrinkInProof hB hm
  have h0 := hE X C k β e σ r 0 1 hC shrinkInProof (l.detIdentityZeroLeOne 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := valueEqZero_1028 l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [SpaceMvPolynomialIsCoveringMapOnData.genusImpl]
  push_cast at h0 ⊢
  linarith

end Arithmetic.MilnorWood.CountImpl
