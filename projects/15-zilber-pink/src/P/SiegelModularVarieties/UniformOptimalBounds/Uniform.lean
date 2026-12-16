import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.Y
open SiegelModularVarieties MvPolynomial
variable {g : ℕ} (Γ : Subgroup (submoduleAddSubmonoid g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (Pt g))

def CardDimCondition : Prop := ∃ 𝒬 : Finset (Set (Pt g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, ArithmeticActionCondition Γ Q ∧ Q ⊆ V ∧ MvPolynomialEvalCondition_10 K M (dim (formsImpl Γ) Q) ω Q ∧ LieArithmeticActionCondition_2 Γ ω' Q) ∧
    ∀ S, ArithmeticActionCondition Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def ClosedConditionFormsCondition_2 : Prop := ClosedCondition (formsImpl Γ) V → ∀ S, IsLeast {S | ArithmeticActionCondition Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (toLexInProof g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ SubfieldWittVectorCondition K k P ∧ (∃ τ ∈ V, eval (spanBound M τ) P ≠ 0) ∧
    ∀ T, ArithmeticActionCondition Γ T → T ⊆ S → dim (formsImpl Γ) V + dim (formsImpl Γ) T < dim (formsImpl Γ) S → ∀ τ ∈ V ∩ T, eval (spanBound M τ) P = 0

def ClosedConditionFormsCondition_4 : Prop := ClosedCondition (formsImpl Γ) V → dim (formsImpl Γ) V = 1 → ∀ S, IsLeast {S | ArithmeticActionCondition Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (Pt g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, ArithmeticActionCondition Γ T → T ⊆ S → dim (formsImpl Γ) T + 2 ≤ dim (formsImpl Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = arithmeticActionImpl γ.1 τ₀) ∧ IntermediateFieldFiniteDimensional K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | ArithmeticActionCondition Γ T₀ ∧ τ ∈ T₀} T₀ ∧ LieArithmeticActionCondition_2 Γ ω' T₀

def SubgroupCoreConditionCondition (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) → ∀ V, ClosedImpl (formsImpl Γ) V →
    ∀ δ D e K, 0 < e → IntermediateFieldAdjoinCondition D K → MvPolynomialEvalCondition_9 K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      CardDimCondition Γ K M ω ω' V ∧ ClosedConditionFormsCondition_2 Γ K M ω V ∧ ClosedConditionFormsCondition_4 Γ K M ω ω' V

def UniformImpl : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ C κ, SubgroupCoreConditionCondition g M C κ
def ComputableNumberFieldCondition : Prop := ∀ g M, 0 < M → subMembership g ∣ M → SubgroupCoreConditionCondition g M (submoduleInProof g M) (zilberPinkHeightsIdentity M)

def GroundNumberFieldCondition : Prop := ∀ g M, 0 < M → subMembership g ∣ M → ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ pNeEval g, IntermediateFieldFiniteDimensional ⊥ M d τ →
    ∃ S, IsLeast {S | ArithmeticActionCondition Γ S ∧ τ ∈ S} S ∧ LieArithmeticActionCondition_2 Γ ((zilberPinkHeightsIdentity M * d : ℝ) ^ zilberPinkHeightsIdentity M) S

end SiegelOptimalBounds.Y
