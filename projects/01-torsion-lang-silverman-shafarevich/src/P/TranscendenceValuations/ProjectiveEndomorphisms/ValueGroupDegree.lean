import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.TranscendenceValuations.ProjectiveEndomorphisms.ToMultisetToSyn
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl
open ProjectiveDynamics MvPolynomial Module ValuationHeightToolkit
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev submoduleInProof_10 (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def Bd (K : ℕ) (p : submoduleInProof_10 ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def subgroupInProof_8 (P : ModelEmbZetaZetaData L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def evalEqDerivation (ξ : Fin (ν + 1) → submoduleInProof_10 ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure ValuationAlgebraMapNatTraceDualData (Φ : Fin (ν + 1) → ModelEmbZetaZetaData L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → submoduleInProof_10 ν L) (β : L) : Prop where
  ne : (evalEqDerivation ξ).det ≠ 0
  hValueNeZero_11 : β ≠ 0
  int : ∀ a, Bd O K (ξ a) 1
  phi : ∀ a, Bd O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  valuationLtIsAlgebraic : ∀ a, subgroupInProof_8 O (C β⁻¹ * Φ a) e
  high : ∀ (P : ModelEmbZetaZetaData L ν) (n : ℕ), subgroupInProof_8 O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (evalEqDerivation ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (submoduleSubmoduleZMod ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def logSubIff (a : ℕ) (ξ : Fin (ν + 1) → submoduleInProof_10 ν L) (β : L) : L :=
  (Matrix.of fun α γ : submoduleSubmoduleZMod ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : ModelEmbZetaZetaData L ν)).coeff γ.1).det
end

end
end DynamicalSmallPoints.ContainsSpecialLinearImpl
