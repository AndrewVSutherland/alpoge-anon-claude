import P.MilnorWoodMethod.LaurentPlaneModels.Frames

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure CommGroupTopologicalSpaceOpenData (φ f : B) (b : Fin k → B) (u : ComputableIrreducibleCondition k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : BijectiveOfRealCondition φ b
  finite : ∀ T, (pts φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (pts φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.aevalEqAlgebraMap univ, x z φ = z.1 ∧ x z f = z.2

def MvPolynomialEvalCondition_19 (u : ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def RelIndexCondition (u : ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (zModGtAdd u Δ).MvPolynomialEvalCondition_3 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.aevalEqAlgebraMap (ball β r), ‖h z‖ ≤ M

end Arithmetic.MilnorWood.PointedCurveAlgebra
