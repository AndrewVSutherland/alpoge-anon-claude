import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubmonoidNormalizer
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearCardCondition_12 : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, isAdicCompleteIdeal z ∈ Submodule.span ℚ (isAdicCompleteIdeal '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def ContainsSpecialLinearSubmonoid : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → DerivationConstLinOrdCases g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SubmonoidCondition_2 y → 2 ≤ B → (∀ k γ, SubGenBotBotMemCases A k γ → Bd (B ^ (k + 1)) (y γ)) →
  ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ φ : DerivationConstLinOrdCases g ℤ →+ DerivationConstLinOrdCases g ℤ,
    (∀ γ, Dv l (φ (y γ))) ∨ ArithmeticSubmoduleMatrixCondition K c fun γ => Dv l (φ (y γ))
def ContainsSpecialLinearCondition_8 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G) (y : DerivationConstLinOrdCases g ℤ) (B : ℝ), 2 ≤ B →
  Bd B y → (∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1 ∧ Bd B (σ' a).1 ∧ Bd B (σ' a)⁻¹.1) →
  (∀ k γ, SubGenBotBotMemCases A k γ → Bd ((B ^ c) ^ (k + 1)) (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) ∧ Bd ((B ^ c) ^ (k + 1)) (kroneckerMapCast_2 (σ γ)) ∧
    Bd ((B ^ c) ^ (k + 1)) (kroneckerMapCast_2 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, SubGenBotBotMemCases A c (w i)) ∧
    LinearIndependent ℝ (fun i => spanInsert (kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      spanInsert (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) ∈ submoduleInProof_67 (Set.range fun i => kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹)
def ContainsSpecialLinearPosDefCondition_2 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ pNeEval g, ∃ H : DerivationConstLinOrdCases g ℝ, H.PosDef ∧
  (∀ y z, traceEnd y (endInProof_6 (ofRealIdentity τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Bd B (ofRealIdentity τ) → Bd (B ^ 2) H ∧ Bd (B ^ 2) H⁻¹) ∧
  ∀ A B : matrixSymplecticGroup g ℝ, (fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * ofRealIdentity τ * B * ofRealIdentity τ * J (Fin g) ℝ).trace
def ContainsSpecialLinearLieCondition_6 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, SubSubmoduleCondition 𝔩 τ → AddSubmonoidFormIsHomogeneousData 𝔩 N v → Dd (ofRealIdentity τ) (ofRealIdentity τ) (spanInsert v) = 0 ∧
  (∀ y, traceEnd (y * spanInsert v - spanInsert v * y) (endInProof_6 (ofRealIdentity τ) (y * spanInsert v - spanInsert v * y)) ≤ 4 * N ^ 2 * traceEnd y (endInProof_6 (ofRealIdentity τ) y)) ∧
  (∀ B, 1 ≤ B → Bd B (ofRealIdentity τ) → Bd (C * N * B ^ 4) v) ∧ (∀ x, Dd x x (spanInsert v) = 0 → x ∈ submoduleInProof_2 𝔩.normalizer) ∧
  ∀ (α : submoduleAddSubmonoid g) lieInProof_138, numberFieldHeight (derivationInProof α.1) 𝔩 lieInProof_138 → AddSubmonoidFormIsHomogeneousData lieInProof_138 N (kroneckerMapCast_2 α * v * kroneckerMapCast_2 α⁻¹)
def ContainsSpecialLinearLieCondition_9 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → DerivationConstLinOrdCases g ℤ) (B : ℝ), SubSubmoduleCondition 𝔩 τ → AddSubmonoidFormIsHomogeneousData 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, Bd B (x i)) → LinearIndependent ℝ (fun i => spanInsert (x i)) →
  Stab (Dd (ofRealIdentity τ) (ofRealIdentity τ)) (Set.range x) → (∀ y ∈ submoduleInProof_67 (Set.range x), y * spanInsert v = spanInsert v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Dv l (x i * v - v * x i)) → l ∣ m
def ContainsSpecialLinearFamCondition : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, FamImpl ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, submoduleInProof_7 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, SubSubmoduleCondition 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : DerivationConstLinOrdCases g ℤ), (∀ γ, Dv l (kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def ContainsSpecialLinearFamCondition_3 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  FamImpl ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → submoduleInProof_7 (ρ false) A B → Bd B (kroneckerMapCast ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, SubSubmoduleCondition 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, Dv l (kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def SubringAffineHeightCondition : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 𝔥 lieInProof_140 (N : ℕ), FamImpl ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, LieValuationPrimesCondition_3 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → LieValuationPrimesCondition_3 lieInProof_140 (τ false) → MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N →
  SubSubmoduleCondition lieInProof_140 (s false) → MatrixDerivationCondition (s false) ((N + 2) ^ c)

end SiegelModularVarieties.GaloisOrbitLemmas
