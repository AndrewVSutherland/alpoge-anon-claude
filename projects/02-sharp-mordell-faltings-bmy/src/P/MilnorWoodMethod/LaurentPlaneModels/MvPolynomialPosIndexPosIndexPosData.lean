import P.MilnorWoodMethod.LaurentPlaneModels.RelIndexCondition

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure CoeffDegreeCondition (φ f : B) (b : Fin k → B) (u : ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends CommGroupTopologicalSpaceOpenData φ f b u x where
  cardBound : (zModGtAdd u Δ).MvPolynomialEvalCondition
  supportMatrix : MvPolynomialEvalCondition_19 u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.aevalEqAlgebraMap univ, h z = x z y) ↔ RelIndexCondition u Δ h

structure MvPolynomialPosIndexPosIndexPosData (u : ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ arithmeticInProof_5 (e i) r, σ i s ∈ u.aevalEqAlgebraMap univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.aevalEqAlgebraMap (ball β r), ∃! p : ι × ℂ, p.2 ∈ arithmeticInProof_5 (e p.1) r ∧ σ p.1 p.2 = z
  differentiableAtGtTop : ∀ h, (zModGtAdd u Δ).OpensDifferentiableAtToMulData h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (arithmeticInProof_5 (e i) r)

end Arithmetic.MilnorWood.PointedCurveAlgebra
