import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
    (β : ℂ → inrIdentitySubmodule G d e) : Prop where
  analyticAtGtPolynomial : AnalyticOnNhd ℂ β HsInProof
  mem : ∀ u ∈ HsInProof, β u ∈ S
  powDvdIdeal : ∃ C : ℝ, ∀ u ∈ HsInProof, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def ExpCondition_15 (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def ExpCondition_11 (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def MvPolynomialSubgroupCondition_12 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f HsInProof →
    (∀ u ∈ HsInProof, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → ZModTailDistSigData G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β HsInProof ∧ ∀ u ∈ HsInProof, (f u, β u) ∈ S) ∧
      ∀ u ∈ HsInProof, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = inrIdentity γ (β u)
def MvPolynomialSubgroupCondition_25 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_4 → MvPolynomialSubgroupCondition_12
def MvPolynomialSubgroupCondition_9 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ φ : inrIdentitySubmodule G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, inrIdentity γ p.2) = φ p) →
    (∀ (β : ℂ → inrIdentitySubmodule G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ relativeInequalityAtDet (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → ExpCondition_15 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def MvPolynomialAnalyticOnNhdCondition_2 : Prop := MatrixIntermediateFieldCondition_3 → AddSubgroupCardCondition → ModelClosedConditionCondition_2 → MvPolynomialSubgroupCondition_12 → MvPolynomialSubgroupCondition_9
def MvPolynomialAnalyticOnNhdCondition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a HsInProof → (∀ u ∈ HsInProof, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ HsInProof, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → ExpCondition_11 fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def MvPolynomialSubgroupCondition_22 : Prop := MvPolynomialIsConnectedCondition → MvPolynomialAnalyticOnNhdCondition
def MvPolynomialSubgroupCondition_29 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ F : inrIdentitySubmodule G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, inrIdentity γ p.2) = F p) → (∀ β, Lift h S β → ExpCondition_11 fun u => F (β u)) →
    PolynomialMvPolynomialCondition_2 S Prod.fst F
def DifferentiableOnExpCondition_2 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialIsConnectedCondition → MvPolynomialSubgroupCondition_12 → MvPolynomialAnalyticOnNhdCondition → MvPolynomialSubgroupCondition_29
def DifferentiableOnExpCondition : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k HsInProof → (∃ C : ℝ, ∀ u ∈ HsInProof, |(k u).im| ≤ C * (1 + u.im)) →
  ExpCondition_15 fun u => |(k u).re|
def AnalyticOnNhdMapsToCondition_6 : Prop := DifferentiableOnMapsToCondition → DifferentiableOnExpCondition
def AnalyticOnNhdMapsToCondition_2 : Prop := ∀ (g : ℕ) (β : ℂ → submoduleInProof_9 g), AnalyticOnNhd ℂ β HsInProof → Set.MapsTo β HsInProof (submoduleInProof_11 g) →
  ∃ C : ℝ, ∀ u ∈ HsInProof, (∀ p, ‖β u p‖ ≤ C * zilberPinkHeightsIdentity u) ∧ ∀ i j, |castAddNatAdd (β u) i j| ≤ C * zilberPinkHeightsIdentity u
def IdealConditionMatrixCondition_2 : Prop := LamAlgebraicNumbersCondition → NumberFieldIsCMCondition → IdealCondition → DifferentiableOnMapsToCondition → AnalyticOnNhdMapsToCondition_2
def MatrixPosDefCondition_4 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), AnalyticOnNhdMatrixCondition ℝ H {u0} → AnalyticOnNhdMatrixCondition ℝ K {u0} → AnalyticOnNhdMatrixCondition ℝ y {u0} → AnalyticOnNhdMatrixCondition ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, matrixInProof_35 ℝ H u w = H u * matrixInProof_35 ℝ K u (I * w) ∧
      H u * matrixInProof_35 ℝ y u w = matrixInProof_35 ℝ q u (I * w)) →
    0 ≤ relativeInequalityAtDet (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (relativeInequalityAtDet (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → matrixInProof_35 ℝ y u0 1 = 0)
def AnalyticOnNhdCondition : Prop := U1Impl → MatrixPosDefCondition_4

end OptimalSubvarieties.UniformizingMaps
