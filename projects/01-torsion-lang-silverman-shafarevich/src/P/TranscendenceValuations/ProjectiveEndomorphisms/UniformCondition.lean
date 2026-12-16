import P.TranscendenceValuations.ProjectiveEndomorphisms.ContainsSpecialLinear2
import P.TranscendenceValuations.ProjectiveEndomorphisms.OverCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.BindFlat
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination
open MvPolynomial Module Matrix FunctionFieldHeights ProjectiveDynamics ProjectiveDynamics.L ProjectiveDynamics.C DynamicalSmallPoints.FilterExpCondition_3
open DynamicalSmallPoints (arithmeticActionSubring)
noncomputable section

def NumberFieldFinrankCondition_297 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : ProjectiveDynamics.EncPrimrecCondition K N s) (X Y : Set (MvPolynomialCarrier K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y → ¬ GeneralPositionImpl (c * s ^ c) X
def NumberFieldFinrankCondition_361 (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, ProjectiveDynamics.EncPrimrecCondition K N (e j)) (X : ℕ → Set (MvPolynomialCarrier K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).IdealMvPolynomialBaseDenData (X j) (X (j + 1))) → (∀ j ≤ L, SubmoduleCondition U (X j)) →
  ∃ intermediateFieldInProof : (K →+* AlgebraicClosureCarrier) → (K →+* AlgebraicClosureCarrier) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', intermediateFieldInProof σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      logNumberField K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', intermediateFieldInProof σ σ' → ∃ γ : Fin (N + 1) → ModelEmbZetaZetaData AlgebraicClosureCarrier N, IsHomogeneousBindCondition (W ^ k) γ ∧
      subalgebraMvPolynomial (W ^ k) (X 0) fun x => ∃ a : AlgebraicClosureCarrier, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def NumberFieldSubringCondition_8 : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.EncPrimrecCondition K N δ) (σ : K →+* AlgebraicClosureCarrier)
  (g : subringInProof_17 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → KeepKeepData g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPositionImpl (c * finrank ℚ K ^ c) (arithmeticActionSubring f ε)
def NumberFieldFinrankCondition_247 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ iteratedTower (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : ProjectiveDynamics.EncPrimrecCondition K N s)
  (X Y : Set (MvPolynomialCarrier K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + logNumberField K) ≤ U → Φ.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y →
    ∃ u : GL (Fin (N + 1)) K, subalgebraMvPolynomial b X fun x => ht (u.1.mulVec x) ≤ η * U
def NumberFieldFinrankCondition_350 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ iteratedTower (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.EncPrimrecCondition K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPositionImpl (c * finrank ℚ K ^ κ) (arithmeticActionSubring f ε)
def LamNumberFieldCondition_10 : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : MvPolynomialReflMoveIntegerCases K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def NumberFieldProjectivizationCondition_8 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPositionImpl D {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x} → (∀ P ∈ S, f.PderivGtCondition P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : MvPolynomialReflMoveIntegerCases K q n T, ∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν)
def NumberFieldSubmoduleCondition_18 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (D : ℕ) (x : MvPolynomialCarrier K 2),
  x ≠ 0 → ¬ f.submoduleInProof_22 x → ¬ GeneralPositionImpl D {y | ∃ j ≤ c * D ^ c, y = f.arithmeticActionImpl^[j] x} → Nonempty (FinSubfieldOverData f δ0 D (c * D ^ c) x)
def NumberFieldGeneralPositionCondition_3 : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (casesZero : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, ProjectiveDynamics.EncPrimrecCondition K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, casesZero^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (casesZero s) = δ * m s) →
  (∀ s, GeneralPositionImpl (c * finrank ℚ K ^ κ) (numberFieldInProof (specialisesElim casesZero ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def NumberFieldSubmoduleCondition_6 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (D a : ℕ)
  (x : MvPolynomialCarrier K 2) (ε : ℝ) (Z : FinSubfieldOverData f δ0 D a x), ¬ f.submoduleInProof_22 x → x ∈ arithmeticActionSubring f.xIdentity_2 ε → (∀ s, ¬ subringInProof_45 (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def NumberFieldSubfieldCondition_3 : Prop := ∃ c ≤ iteratedTower (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (P : Pt (subfieldInProof K) 2)
  (O : PlaceImpl (subfieldInProof K) P.Φ) (z : P.Φ) (x : MvPolynomialCarrier K 2) (ε : ℝ), Over (grpOver f δ0) P P → logDet P → subringInProof_45 P → submoduleMatrix_2 P O → LstSubgroupCondition P O z →
    O.AlgebraMapCondition_3 P.y (up x) → ¬ f.submoduleInProof_22 x → x ∈ arithmeticActionSubring f.xIdentity_2 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def NumberFieldProjectivizationCondition_7 : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPositionImpl D {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x} → (∀ P ∈ S, f.submoduleInProof_22 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : MvPolynomialReflMoveIntegerCases K (δ ^ 2) n T, ∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν)) ∨ Nonempty (StepBindBindData f σ b D n J)
def NumberFieldGeneralPositionCondition_4 : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* AlgebraicClosureCarrier) (m : ℕ) (C : IdealIndRenameBindData σ m) (X : Set (MvPolynomialCarrier K 1))
  (g : GL (Fin 3) AlgebraicClosureCarrier) (U : ℝ), 1 ≤ U → GeneralPositionImpl (c * m ^ c) X → (∀ t ∈ X, ValuationHeightToolkit.affineHeightImpl (g.1 *ᵥ C.mvPolynomialEqAeval (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def UniformConditionCondition_7 : Prop := NumberFieldFinrankCondition_297 → (∀ N, NumberFieldFinrankCondition_361 N) → NumberFieldSubringCondition_8 → (∀ N, 1 ≤ N → NumberFieldFinrankCondition_247 N) → NumberFieldFinrankCondition_350
def UniformCondition_12 : Prop := NumberFieldFinrankCondition_350 → NumberFieldMvPolynomialCondition_29 ∧ NumberFieldMvPolynomialCondition_90
def UniformCondition_16 : Prop := NumberFieldFinrankCondition_297 → NumberFieldFinrankCondition_361 1 → LamNumberFieldCondition_10
def UniformCondition_14 : Prop := NumberFieldFinrankCondition_350 → LamNumberFieldCondition_10 → NumberFieldFinrankCondition_83
def UniformCondition_19 : Prop := NumberFieldFinrankCondition_350 → NumberFieldProjectivizationCondition_8 → LamNumberFieldCondition_10 → NumberFieldProjectivizationCondition_2
def UniformCondition_17 : Prop := NumberFieldFinrankCondition_350 → NumberFieldProjectivizationCondition_7 → LamNumberFieldCondition_10 → UniformImpl

end
end EffectiveElimination
