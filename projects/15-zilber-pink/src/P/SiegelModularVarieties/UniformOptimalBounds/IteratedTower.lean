import P.SiegelModularVarieties.LieNormalizers.Base

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

def SubfieldWittVectorCondition {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def MvPolynomialEvalCondition_9 (K : Set ℂ) (M δ : ℕ) (V : Set (Pt g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (toLexInProof g M) ℂ), (∀ P ∈ 𝒢, SubfieldWittVectorCondition K δ P) ∧
    V = {τ ∈ pNeEval g | ∀ P ∈ 𝒢, eval (spanBound M τ) P = 0}

def MvPolynomialEvalCondition_10 (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (Pt g)) : Prop :=
  ∀ c : Fin (w + 2) → toLexInProof g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ SubfieldWittVectorCondition K e P ∧
    ∀ τ ∈ W, eval (spanBound M τ ∘ c) P = 0

def IntermediateFieldAdjoinCondition (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def LieArithmeticActionCondition_2 (Γ : Subgroup (submoduleAddSubmonoid g)) (ω : ℝ) (S : Set (Pt g)) : Prop :=
  ∃ (γ : submoduleAddSubmonoid g) (𝔥 : Lie g), S = fixedFieldMemIcc Γ (arithmeticActionImpl γ.1 '' existsSurjectiveMapRingHom 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : matrixSymplecticGroup g ℤ, B = derivationInProof Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def FormsNcardCondition (Γ : Subgroup (submoduleAddSubmonoid g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (Pt g)) : Prop :=
  {W | ClosedConditionCondition (formsImpl Γ) Γ V W}.Finite ∧ ({W | ClosedConditionCondition (formsImpl Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, ClosedConditionCondition (formsImpl Γ) Γ V W → MvPolynomialEvalCondition_10 K M (dim (formsImpl Γ) W) ω W ∧
      ∃ S, IsLeast {S | ArithmeticActionCondition Γ S ∧ W ⊆ S} S ∧ LieArithmeticActionCondition_2 Γ ω' S

def NumberFieldFinrankCondition_5 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) → ∀ V, ClosedImpl (formsImpl Γ) V →
    (∃ δ D K, IntermediateFieldAdjoinCondition D K ∧ MvPolynomialEvalCondition_9 K M δ V) ∧
    ∀ δ D e K, 0 < e → IntermediateFieldAdjoinCondition D K → MvPolynomialEvalCondition_9 K M δ V →
      FormsNcardCondition Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def UniformImpl : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ C κ, NumberFieldFinrankCondition_5 g M C κ

def subMembership (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def zilberPinkHeightsIdentity (M : ℕ) : ℕ := ack 5 (M + 999)
def submoduleInProof (g M δ e : ℕ) : ℕ := iteratedTower (16 * g ^ 4 + 40) (δ + e + zilberPinkHeightsIdentity M)

def ComputableNumberFieldCondition : Prop := ∀ g M, 0 < M → subMembership g ∣ M → NumberFieldFinrankCondition_5 g M (submoduleInProof g M) (zilberPinkHeightsIdentity M)

theorem ComputableNumberFieldCondition.iocLeB (h : ComputableNumberFieldCondition) : UniformImpl := fun g =>
  ⟨subMembership g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end SiegelOptimalBounds
