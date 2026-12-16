import P.ShafarevichVarieties.AlternantForms.ArithmeticUnivCondition

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties

def SubringGenCondition_3 {σ : DepTauCardDepData} {A J' : Type} [CommRing A] (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P P₂ : GenData σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ tangent (gen G') φ x) → P₂.natDegreeIdentity φ β' x w = P.natDegreeIdentity φ β x w

def AddSubmonoidValuationBoundCondition {σ : DepTauCardDepData} (J : Type) {J' : Type} (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop := SubmonoidCondition_4 J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → addSubmonoidInProof σ.N) P₂, ChartMvPolynomialChartAtSourceData U G₂ G' P₂ → (∀ y ∈ U, SubringGenCondition_3 (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖valuationBound_10 ϑ G' P₂ y v‖ = ‖valuationBound_10 ϑ G' P y v‖

def AddSubmonoidCondition_2 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : AddSubmonoidIsFormCondition σ.N' J') (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ),
    PosContContinuousOnAnalyticOnNhdData (σ.r * σ.n) σ.d' 0 0 c θ ∧ AddSubmonoidNilValuationBoundGenData J u u' θ ϑ ν ∧ AddSubmonoidValuationBoundCondition J ϑ

end ProjectiveVarieties
