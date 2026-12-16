import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace pointwiseSubmodule

theorem charpolyIdentityEqENNReal_2 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (m : ℕ) (x : X) :
    U.charpolyIdentity (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + detIdentity (U.p x) := by
    have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    SpaceMvPolynomialIsCoveringMapOnData.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end pointwiseSubmodule

theorem pointwiseSubmodule : ModelConditionCondition_56 := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.detIdentityZeroLeOne n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < sNeMass (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [sNeMass, detIdentity]
  obtain ⟨F, hF, hF0, hF1Impl, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have hPullIdentity_5 : F ∈ U.countableLeIntermediateField φ := by
    have hd : U.charpolyIdentity (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (pointwiseSubmodule.charpolyIdentityEqENNReal_2 U (n + 1))
    show F ∈ U.specialisesLeLogHeight _
    rw [← hd]
    exact hF
  have hasCompactSupportInProof_6 : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ hasCompactSupportInProof_6 F hPullIdentity_5
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with isLocalInProof
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have hNeInProof : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have hspanImpl := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.isBoundedAtImInftyGtModularForm (φ + (c' : ℝ) • U.α) := by
    rw [← hspanImpl]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, isLocalInProof, hF0, mul_one, hk]
    exact inv_mul_cancel₀ hNeInProof
  · intro x hx hxneImpl
    simp only [Pi.smul_apply, smul_eq_mul, isLocalInProof, hF1Impl x hx hxneImpl, mul_zero]

end Arithmetic.MilnorWood.CountImpl
