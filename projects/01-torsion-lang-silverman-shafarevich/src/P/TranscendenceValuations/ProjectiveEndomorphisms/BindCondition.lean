import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
import P.TranscendenceValuations.ProjectiveEndomorphisms.BindAssociated
import P.TranscendenceValuations.ProjectiveEndomorphisms.DerivationIsAlgebraicCondition
set_option autoImplicit false

namespace DynamicalSmallPoints
open MvPolynomial Module FunctionFieldHeights ProjectiveDynamics ProjectiveDynamics.L
noncomputable section

def arithmeticActionSubring {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : ProjectiveDynamics.EncPrimrecCondition K N e) (ε : ℝ) : Set (MvPolynomialCarrier K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.arithmeticActionImpl^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def submoduleSize : Prop := ∀ N (f : subringInProof_17 N) (q : P N), 2 ≤ f.d → Prime q → SubfieldWittVectorCondition q → submoduleMatrix_2 f q → q.IsHomogeneous 1
def SubringPrimeCondition : Prop := ∀ N (f f' : subringInProof_17 N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : AlgebraicClosureCarrier), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → submoduleMatrix_2 f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def SubringPullCondition : Prop := ∀ N (f f' : subringInProof_17 N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → IsHomogeneousBindCondition k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → ProjectiveVarietiesCondition_3 γ ∨ KeepKeepData f
def SubmoduleSizeNumberFieldCondition : Prop := submoduleSize → SubringPrimeCondition → SubringPullCondition
def NumberFieldSubringCondition_3 : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.EncPrimrecCondition K N δ) (σ : K →+* AlgebraicClosureCarrier)
  (g : subringInProof_17 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → KeepKeepData g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPositionImpl (c * finrank ℚ K ^ c) (arithmeticActionSubring f ε)
def SubmoduleSizeNumberFieldCondition_2 : Prop := submoduleSize → NumberFieldFinrankCondition_71 → NumberFieldSubringCondition_3
def NumberFieldFinrankCondition_2 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : ProjectiveDynamics.EncPrimrecCondition K N s)
  (X Y : Set (MvPolynomialCarrier K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + logNumberField K) ≤ U → Φ.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y →
    ∃ u : GL (Fin (N + 1)) K, subalgebraMvPolynomial b X fun x => ht (u.1.mulVec x) ≤ η * U
def NumberFieldFinrankCondition_111 : Prop := DerivationIsAlgebraicCondition → ∀ N, 1 ≤ N → NumberFieldFinrankCondition_2 N
def HImageDisjointAckConditionCondition : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.EncPrimrecCondition K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPositionImpl (c * finrank ℚ K ^ κ) (arithmeticActionSubring f ε)
def IsWeightedHomogeneousCondition_2 : Prop := NumberFieldFinrankCondition_71 → (∀ N, ModelSequenceOfBlowupsCondition_2 N) → SubringPullCondition → NumberFieldSubringCondition_3 → (∀ N, 1 ≤ N → NumberFieldFinrankCondition_2 N) → HImageDisjointAckConditionCondition
def BindCondition : Prop := HImageDisjointAckConditionCondition → NumberFieldMvPolynomialCondition_29 ∧ NumberFieldMvPolynomialCondition_90

end
end DynamicalSmallPoints
