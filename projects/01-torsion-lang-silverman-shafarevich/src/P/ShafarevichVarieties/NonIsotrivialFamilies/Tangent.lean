import P.ShafarevichVarieties.NonIsotrivialFamilies.Hyperbolic

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces

abbrev addSubmonoidInProof (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def IsFormImpl (d : ℕ) (F : addSubmonoidInProof n) : Prop := F.IsHomogeneous d ∧ IsSmoothForm F

def tangentImpl (F : addSubmonoidInProof n) : Submodule ℂ (addSubmonoidInProof n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def ValuationSubringAbsoluteValueData (d : ℕ) (Φ : ℂ → addSubmonoidInProof n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def HasDerivAtCoeffCondition (Φ : ℂ → addSubmonoidInProof n) (ξ : addSubmonoidInProof n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def IsHomogeneousTendstoCondition {T : Type} (d : ℕ) (l : Filter T) (Φ : T → addSubmonoidInProof n) (F : addSubmonoidInProof n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def matrixGram {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def AnalyticAtExpCondition (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure PosContContinuousOnAnalyticOnNhdData (d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, IsFormImpl d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangentImpl F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ finiteIndexInProof : T → addSubmonoidInProof n) (F η η' : addSubmonoidInProof n), IsSmoothForm F → IsHomogeneousTendstoCondition d l Φ F →
    IsHomogeneousTendstoCondition d l ξ η → IsHomogeneousTendstoCondition d l finiteIndexInProof η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (finiteIndexInProof t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → addSubmonoidInProof n) (ξ : Fin p → ℂ → addSubmonoidInProof n) (η : addSubmonoidInProof n) (t₀ : ℂ), ValuationSubringAbsoluteValueData d Φ t₀ →
    IsSmoothForm (Φ t₀) → (∀ a, ValuationSubringAbsoluteValueData d (ξ a) t₀) → HasDerivAtCoeffCondition Φ η t₀ →
    0 < matrixGram (fun a => θ (Φ t₀) (ξ a t₀)) →
      AnalyticAtExpCondition (fun t => matrixGram fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        AnalyticAtExpCondition (fun t => matrixGram fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure AddSubmonoidEuclideanSpaceData (d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends PosContContinuousOnAnalyticOnNhdData d r c θ where
  normLePow_2 : ∀ (Φ : ℂ → addSubmonoidInProof n) (η : addSubmonoidInProof n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsFormImpl d (Φ s)) →
    t ∈ Metric.ball t₀ R → HasDerivAtCoeffCondition Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ finiteIndexInProof : addSubmonoidInProof n) (g : GL (Fin n) ℂ), IsFormImpl d F → ξ.IsHomogeneous d → finiteIndexInProof.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val finiteIndexInProof)⟫_ℂ = ⟪θ F ξ, θ F finiteIndexInProof⟫_ℂ

def ProjectiveVarietiesCondition_4 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  AddSubmonoidEuclideanSpaceData d r c θ

end SmoothHypersurfaces
