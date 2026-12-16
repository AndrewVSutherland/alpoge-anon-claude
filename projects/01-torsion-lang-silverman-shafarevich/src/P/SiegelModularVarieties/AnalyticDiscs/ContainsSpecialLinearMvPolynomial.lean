import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearAevalIdentity : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ pNeEval g, (∀ (γ : submoduleAddSubmonoid g) x, aevalIdentity_28 (arithmeticActionImpl γ.1 τ) (castMatrix ℝ γ *ᵥ x) = aevalIdentity_28 τ x) ∧
  (∀ B, 1 ≤ B → Bd B (ofRealIdentity τ) → Bd (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ pNeEval g,
    (∀ (B μ : ℝ) (A : matrixSymplecticGroup g ℝ), 0 ≤ μ → Bd B (ofRealIdentity τ) → Bd B (ofRealIdentity τ') → (∀ x, aevalIdentity_28 τ' (A *ᵥ x) ≤ μ ^ 2 * aevalIdentity_28 τ x) →
      Bd (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : submoduleAddSubmonoid g, Eqv κ (arithmeticActionImpl γ.1 τ) (arithmeticActionImpl γ.1 τ')) ∧
      (∀ B, Bd B (ofRealIdentity τ) → Bd (κ * B) (ofRealIdentity τ')) ∧
      ∀ (B : ℝ) (γ : submoduleAddSubmonoid g), τ' = arithmeticActionImpl γ.1 τ → Bd B (ofRealIdentity τ) → Bd (C * B * κ) γ.1 ∧ Bd (C * B * κ) (γ⁻¹).1
def ContainsSpecialLinearMvPolynomial : Prop := ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → CardNatAbsCondition X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := mvPolynomialEqLam r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ HsInProof, eval (mvPolynomialEqLam r y u) (mvPolynomialInProof_16 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → EvalGtNcardCondition (mvPolynomialInProof_16 h) b o') ∧ eval o D ≠ 0 ∧ (evalGt (mvPolynomialInProof_16 h) b o).Finite ∧
    (evalGt (mvPolynomialInProof_16 h) b o).Nonempty ∧ ((evalGt (mvPolynomialInProof_16 h) b o).ncard : ℝ) ≤ X ∧ EvalGtMvPolynomialCondition (evalGt (mvPolynomialInProof_16 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → ExpElimCondition (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def ContainsSpecialLinearMvPolynomial_3 : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (g + g) (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid (g + g)))
  (ρ : Bool → Γ →* submoduleAddSubmonoid g), 2 ≤ X → CardNatAbsCondition X h → MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → SubgroupCardCondition S → IsConnected S →
  FamElimInrDepNilData S Γ ρ → (∀ γ ∈ Γ, CoreCondition 4 γ.1 1) → CardInrIdentityCondition X S Γ → LieSymCondition c₀ X S →
  ∃ r y n β mapsToIdentity T A a τ₀, MvPolynomialSubgroupIndKroneckerData (mvPolynomialInProof_16 h) S Γ ρ X r y n β mapsToIdentity T ∧ TwoFamGenSymData c₀ ρ (asIdealLeFinrank S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : submoduleAddSubmonoid g, Bd (Real.exp (X ^ c)) (ofRealIdentity (arithmeticActionImpl α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (arithmeticActionImpl (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, subfieldInProof_3 (fun u => symSubmatrix j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end SiegelModularVarieties.GaloisOrbitLemmas
