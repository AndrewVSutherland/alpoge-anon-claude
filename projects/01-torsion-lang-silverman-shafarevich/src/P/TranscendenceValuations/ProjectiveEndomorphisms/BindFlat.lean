import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.TranscendenceValuations.ProjectiveEndomorphisms.DerivationIsAlgebraicCondition
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLineStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics
open MvPolynomial Module FunctionFieldHeights Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def MvPolynomialIsHomogeneousAlgebraic.up (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (y : MvPolynomialCarrier AlgebraicClosureCarrier 2) : MvPolynomialCarrier AlgebraicClosureCarrier 2 := fun i => eval₂ σ y (f.F i)
def PushLamCondition (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (b : ℕ) (x : MvPolynomialCarrier AlgebraicClosureCarrier 2) : Prop :=
  ¬ GeneralPositionImpl b {y : MvPolynomialCarrier AlgebraicClosureCarrier 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : AlgebraicClosureCarrier), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (g : GL (Fin 3) AlgebraicClosureCarrier) (U : ℝ) : Prop := ∀ y : MvPolynomialCarrier AlgebraicClosureCarrier 2,
  (∃ (m n : ℕ) (c : AlgebraicClosureCarrier), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → ValuationHeightToolkit.affineHeightImpl (g.1 *ᵥ y) ≤ U
structure IdealIndRenameBindData (σ : K →+* AlgebraicClosureCarrier) (m : ℕ) where
  ι : Fin 3 → ModelEmbZetaZetaData K 1
  q : ModelEmbZetaZetaData K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  wEqZero : ∀ t : MvPolynomialCarrier AlgebraicClosureCarrier 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def IdealIndRenameBindData.mvPolynomialEqAeval {σ : K →+* AlgebraicClosureCarrier} {m : ℕ} (C : IdealIndRenameBindData σ m) (t : MvPolynomialCarrier AlgebraicClosureCarrier 1) : MvPolynomialCarrier AlgebraicClosureCarrier 2 := fun i => eval₂ σ t (C.ι i)
structure StepBindBindData (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, IdealIndRenameBindData σ (m j)
  φ : ∀ j, EncPrimrecCondition K 1 (e j)
  X : ℕ → Set (MvPolynomialCarrier K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).IdealMvPolynomialBaseDenData (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, GeneralPositionImpl n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.submoduleInProof_22 fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → PushLamCondition f σ b ((C j).mvPolynomialEqAeval t) → PushLamCondition f σ b ((C j).mvPolynomialEqAeval t') → ∃ c : AlgebraicClosureCarrier, t' = c • t

def NumberFieldProjectivizationCondition_6 : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPositionImpl D {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x} → (∀ P ∈ S, f.submoduleInProof_22 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : MvPolynomialReflMoveIntegerCases K q n T, ∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν)) ∨ Nonempty (StepBindBindData f σ b D n J)
def NumberFieldGeneralPositionCondition_6 : Prop := ProjectiveLineBounds.PreperiodicPolyBound → NumberFieldProjectivizationCondition_6
def AevalIdentityDenseConditionCondition : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* AlgebraicClosureCarrier) (m : ℕ) (C : IdealIndRenameBindData σ m) (X : Set (MvPolynomialCarrier K 1))
  (g : GL (Fin 3) AlgebraicClosureCarrier) (U : ℝ), 1 ≤ U → GeneralPositionImpl (c * m ^ c) X → (∀ t ∈ X, ValuationHeightToolkit.affineHeightImpl (g.1 *ᵥ C.mvPolynomialEqAeval (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def DenseConditionSubsemiringDep : Prop := DerivationIsAlgebraicCondition → AevalIdentityDenseConditionCondition
def NumberFieldFinrankCondition_271 : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (D J : ℕ)
  (C : StepBindBindData f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) AlgebraicClosureCarrier) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, SubmoduleCondition τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def BindCondition_3 : Prop := DerivationIsAlgebraicCondition → ProjectiveLineBounds.PreperiodicPolyBound → NumberFieldFinrankCondition_271
def BindCondition_4 : Prop := NumberFieldMvPolynomialCondition_9 → NumberFieldProjectivizationCondition_6 → AevalIdentityDenseConditionCondition → LamNumberFieldCondition_3 → NumberFieldFinrankCondition_271 → NumberFieldProjectivizationCondition

end
end ProjectiveDynamics
