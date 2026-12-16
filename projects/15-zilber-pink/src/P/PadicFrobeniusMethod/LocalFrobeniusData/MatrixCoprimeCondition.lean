import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : matrixInProof_3.valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (s : matrixInProof_3.DepTauCardDepData) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
  (𝒜 : ∀ M, Set (matrixInProof_3.EtaleCoordinates v C s M)) (Φ : ∀ {M} (a : matrixInProof_3.EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R)
def NonunitsCondition : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), matrixInProof_3.Lift a φ →
  ∃ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def subringMvPolynomial : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.ValuationValuationSubringCondition σ ∨ v.IsAlgebraicValuationCondition σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : FlipCondition s.N ℂ), matrixInProof_3.DenEqvCondition D D d α → a.subringInProof_3 x y E → b.subringInProof_3 x₁ (matrixInProof_3.algebraicIndependentEqZero α y) E₁ → C.SrcTgtCoreConditionToRData σ y y' u →
    C.SrcTgtCoreConditionToRData σ (matrixInProof_3.algebraicIndependentEqZero α y) (matrixInProof_3.algebraicIndependentEqZero β y') u₁ → SrcSubMembershipConstSrcData u u₁ α β → a.subringInProof_3 (σ'.comp x) y' E' → b.subringInProof_3 (σ'.comp x₁) (matrixInProof_3.algebraicIndependentEqZero β y') E₁' →
    E₁ * matrixInProof_3.idealEqFinrank α = k * E → E₁' * matrixInProof_3.idealEqFinrank β = k.map σ * E'
def MatrixCoprimeCondition (D : Dt) (p : ℕ) : Prop := ∀ d α, matrixInProof_3.DenEqvCondition D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ matrixInProof_3.DenEqvCondition D D d' α' ∧
  matrixInProof_3.DenEqvCondition D D (p ^ j) β ∧ matrixInProof_3.Eqv p 3 β 1 ∧ α = α' * β
end PureShimura.PadicFrobenius
