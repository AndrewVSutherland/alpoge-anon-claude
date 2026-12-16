import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticDiscs.KroneckerMapFinSumFinEquiv
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IdealMvPolynomialCondition_13 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (g + g) (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid (g + g)))
  (ρ : Bool → Γ →* submoduleAddSubmonoid g), 2 ≤ X → CardNatAbsCondition X h → MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → SubgroupCardCondition S → IsConnected S →
  FamElimInrDepNilData S Γ ρ → (∀ γ ∈ Γ, CoreCondition 4 γ.1 1) → CardInrIdentityCondition X S Γ → LieSymCondition c₀ X S →
  ∃ r y n β mapsToIdentity T, MvPolynomialSubgroupIndKroneckerData (mvPolynomialInProof_16 h) S Γ ρ X r y n β mapsToIdentity T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : DerivationConstLinOrdCases g ℤ) (K : ℕ) (κ : Fin n → submoduleAddSubmonoid g),
      LieValuationPrimesCondition_3 𝔥 (sym (symSubmatrix false s.2.1)) → AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      MatrixDerivationCondition (sym (symSubmatrix false s.2.1)) (X ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ i,
          ((∃ b, subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b ∧ subfieldInProof_3 (fun u => symSubmatrix true (β i u).1) (submoduleInProof_13 (κ i) b)) →
            symSubmatrix true s.2.1 ≠ submoduleInProof_13 (κ i) (symSubmatrix false s.2.1) → ∀ v' : DerivationConstLinOrdCases g ℤ, ArithmeticSubmoduleMatrixCondition K c fun γ : Γ =>
              Dv l (kroneckerMapCast_2 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ =>
            Dv l (kroneckerMapCast ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end SiegelModularVarieties.GaloisOrbitLemmas
