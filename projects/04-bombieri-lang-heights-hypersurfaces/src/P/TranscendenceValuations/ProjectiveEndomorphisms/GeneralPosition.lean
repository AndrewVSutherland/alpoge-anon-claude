import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction2
import P.TranscendenceValuations.MordellLangCurves.Curves
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics
open MvPolynomial Module FunctionFieldHeights
noncomputable section

abbrev MvPolynomialCarrier (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev ModelEmbZetaZetaData (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure EncPrimrecCondition (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → ModelEmbZetaZetaData K N
  hom : ∀ i, (F i).IsHomogeneous e
  wEqZero : ∀ x : MvPolynomialCarrier (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def EncPrimrecCondition.arithmeticActionImpl (f : EncPrimrecCondition K N e) (x : MvPolynomialCarrier K N) : MvPolynomialCarrier K N := fun i => eval x (f.F i)
def MvPolynomialIsHomogeneousAlgebraic.xIdentity_2 {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic K δ) : EncPrimrecCondition K 2 δ := ⟨f.F, f.hom, f.wEqZero⟩
def EncPrimrecCondition.IdealMvPolynomialBaseDenData (f : EncPrimrecCondition K N e) (X Y : Set (MvPolynomialCarrier K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.arithmeticActionImpl x ∈ Y
def subalgebraMvPolynomial (k : ℕ) (X : Set (MvPolynomialCarrier K N)) (p : MvPolynomialCarrier K N → Prop) : Prop :=
  ∃ (G : ModelEmbZetaZetaData K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def GeneralPositionImpl (k : ℕ) (X : Set (MvPolynomialCarrier K N)) : Prop := ¬ subalgebraMvPolynomial k X fun _ => False
def ht [NumberField K] (x : MvPolynomialCarrier K N) : ℝ := Height.logHeight x / finrank ℚ K
def SubmoduleCondition [NumberField K] (U : ℝ) (X : Set (MvPolynomialCarrier K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def IsHomogeneousBindCondition (k : ℕ) (γ : Fin (N + 1) → ModelEmbZetaZetaData K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → ModelEmbZetaZetaData K N) (M : ModelEmbZetaZetaData K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def ProjectiveVarietiesCondition_3 (γ : Fin (N + 1) → ModelEmbZetaZetaData K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : ModelEmbZetaZetaData K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def logNumberField (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def NumberFieldFinrankCondition_71 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : EncPrimrecCondition K N s) (X Y : Set (MvPolynomialCarrier K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y → ¬ GeneralPositionImpl (c * s ^ c) X
def ModelSequenceOfBlowupsCondition_2 (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, EncPrimrecCondition K N (e j)) (X : ℕ → Set (MvPolynomialCarrier K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).IdealMvPolynomialBaseDenData (X j) (X (j + 1))) → (∀ j ≤ L, SubmoduleCondition U (X j)) →
  ∃ intermediateFieldInProof : (K →+* AlgebraicClosureCarrier) → (K →+* AlgebraicClosureCarrier) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', intermediateFieldInProof σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      logNumberField K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', intermediateFieldInProof σ σ' → ∃ γ : Fin (N + 1) → ModelEmbZetaZetaData AlgebraicClosureCarrier N, IsHomogeneousBindCondition (W ^ k) γ ∧
      subalgebraMvPolynomial (W ^ k) (X 0) fun x => ∃ a : AlgebraicClosureCarrier, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def CardConditionNumberFieldCondition : Prop := ∀ (k : ℕ) (γ : Fin 2 → ModelEmbZetaZetaData AlgebraicClosureCarrier 1), IsHomogeneousBindCondition k γ → ProjectiveVarietiesCondition_3 γ
def CardCondition_2 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ),
  ¬ GeneralPositionImpl (c * finrank ℚ K ^ κ) {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x} ∨ ∀ (σ σ' : K →+* AlgebraicClosureCarrier) (k : ℕ) (γ : Fin 3 → ModelEmbZetaZetaData AlgebraicClosureCarrier 2), IsHomogeneousBindCondition k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → ProjectiveVarietiesCondition_3 γ
def NumberFieldFinrankCondition_2 : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : EncPrimrecCondition K 2 s)
  (X Y : Set (MvPolynomialCarrier K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + logNumberField K) ≤ U → Φ.IdealMvPolynomialBaseDenData X Y → SubmoduleCondition U X → SubmoduleCondition U Y →
    ∃ u : GL (Fin 3) K, subalgebraMvPolynomial b X fun x => ht (u.1.mulVec x) ≤ η * U
structure MvPolynomialReflMoveIntegerCases (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, EncPrimrecCondition K 1 (e ν)
  Y : ℕ → Set (MvPolynomialCarrier K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).IdealMvPolynomialBaseDenData (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, GeneralPositionImpl n (Y ν)
def LamNumberFieldCondition_3 : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : MvPolynomialReflMoveIntegerCases K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def NumberFieldProjectivizationCondition_5 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPositionImpl D {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x} → (∀ P ∈ S, f.PderivGtCondition P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : MvPolynomialReflMoveIntegerCases K q n T, ∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν)

def CardConditionCondition_7 : Prop := NumberFieldFinrankCondition_71 → ModelSequenceOfBlowupsCondition_2 2 → CardCondition_2 → NumberFieldFinrankCondition_2 → NumberFieldMvPolynomialCondition_9
def BindCondition_2 : Prop := NumberFieldMvPolynomialCondition_9 → NumberFieldProjectivizationCondition_5 → LamNumberFieldCondition_3 → NumberFieldProjectivizationCondition_2

end
end ProjectiveDynamics
