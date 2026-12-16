import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticDiscs.MatrixConditionCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearNcardCondition_2 : Prop := ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → ∃ C : ℕ, C ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → EvalGtMvPolynomialCondition P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ maximalIdealIdentity P ρ → C * Y ^ 2 ≤ k → BoundCondition (MinInfDistCondition P) k t 0
def ContainsSpecialLinearMvPolynomial_5 : Prop := ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → ∃ C : ℕ, C ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ) (ρ Y : ℝ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → (evalGt h b o).Finite →
  (evalGt h b o).Nonempty → EvalGtMvPolynomialCondition (evalGt h b o) ρ → 1 ≤ Y → ((evalGt h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  CardInrIdentityCondition Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : AnalyticOnNhdBallMapsToKroneckerData g) (k : ℕ), a.subalgebraSubring ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', BoundCondition InrInlCondition_2 k a a' ∧ a'.β a'.c = submoduleInProof_13 γ q.1

end SiegelModularVarieties.GaloisOrbitLemmas
