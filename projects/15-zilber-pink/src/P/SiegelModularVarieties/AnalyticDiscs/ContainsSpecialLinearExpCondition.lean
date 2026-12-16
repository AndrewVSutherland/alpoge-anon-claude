import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticDiscs.UniqCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearSubmodule_9 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ y : DerivationConstLinOrdCases g ℝ, ∃ F : submoduleInProof_9 g → DerivationConstLinOrdCases g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ submoduleInProof_11 g, (Dd (castAddNatAdd w) (castAddNatAdd w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (castAddNatAdd w) →
    (Bd μ y → Bd (B ^ c * μ) (F w)) ∧ (Bd μ (F w) → Bd (B ^ c * μ) ((Dd (castAddNatAdd w) (castAddNatAdd w) ^ 2) y))
def ContainsSpecialLinearExpCondition_4 : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y Z : ℝ),
  TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (τ₀ false)) → Y ≤ Z → ∃ (v : DerivationConstLinOrdCases g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ Bd (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, LieValuationPrimesCondition_3 𝔥 (τ false) ∧ AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def ContainsSpecialLinearFamCondition_2 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 (A : Set G) (B η : ℝ) (v : DerivationConstLinOrdCases g ℤ),
  FamImpl ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → submoduleInProof_7 (ρ false) A B → Bd B v → ∀ τ ∈ 𝒯, Bd B (ofRealIdentity (τ false)) →
  Dd (ofRealIdentity (τ false)) (ofRealIdentity (τ false)) (spanInsert v) = 0 → η * B ^ c ≤ 1 → (∀ γ, SubGenBotBotMemCases A c γ →
    Bd η ((Dd (ofRealIdentity (arithmeticActionImpl (ρ false γ).1 (τ false))) (ofRealIdentity (arithmeticActionImpl (ρ false γ).1 (τ false))) ^ 2) (spanInsert v))) →
  ∀ τ' ∈ 𝒯, Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false)) (spanInsert v) = 0
def ContainsSpecialLinearExpCondition_2 : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ),
  TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), LieValuationPrimesCondition_3 𝔥 (τ false) ∧
    MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, SubSubmoduleCondition 𝔥 (τ' false)
def ContainsSpecialLinearExpCondition : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ) (α κ : submoduleAddSubmonoid g) b 𝔥 N v
  (K : ℕ), TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (arithmeticActionImpl α.1 (τ₀ false))) → ∀ s ∈ 𝒯, LieValuationPrimesCondition_3 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ pNeEval g → (fun j => cond j (arithmeticActionImpl κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (arithmeticActionImpl κ.1 b) → s true ≠ arithmeticActionImpl κ.1 (s false) →
  MatrixDerivationCondition (s false) (Y ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity →
    ∀ v' : DerivationConstLinOrdCases g ℤ, ArithmeticSubmoduleMatrixCondition K c fun γ =>
      Dv l (kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹))
def ContainsSpecialLinearExpCondition_3 : Prop := ∀ g c₀, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ) (α : submoduleAddSubmonoid g) (T : G) 𝔥 N v
  (K : ℕ), TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (arithmeticActionImpl α.1 (τ₀ false))) → ∀ s ∈ 𝒯, LieValuationPrimesCondition_3 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (arithmeticActionImpl (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ false T).1 - 1) →
  MatrixDerivationCondition (s false) (Y ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity →
    ArithmeticSubmoduleMatrixCondition K c fun γ => Dv l (kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1))

end SiegelModularVarieties.GaloisOrbitLemmas
