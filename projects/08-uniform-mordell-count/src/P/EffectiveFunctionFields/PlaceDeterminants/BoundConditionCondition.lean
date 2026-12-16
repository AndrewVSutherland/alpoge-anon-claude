module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation NumberFieldPlaceCondition)
open Fintype (card)
variable (G : ℕ → ℕ)

def AbsoluteValueMatrixCondition_12 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < addLeCard w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ evalNeTop w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ addLeCard w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ addLeCard w A * (w P.det * w R.det)

def AbsoluteValueInlCondition_3 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < addLeCard w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * addLeCard w (fun α => A α ∘ .inl) ≤
      evalNeTop w (G (card ι + card κ + card μ + card τ)) * addLeCard w A

def AbsoluteValueInlCondition_5 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < addLeCard w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * addLeCard w (fun α => A α ∘ .inl) ^ 2 ≤
      evalNeTop w (G (card ι + card κ + card μ + card τ)) * addLeCard w A ^ 2

def AbsoluteValueInlCondition_4 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < addLeCard w A → 0 < addLeCard w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    addLeCard w A * addLeCard w (fun α => A' α ∘ .inl) ≤
      evalNeTop w (G (card ι + card ι' + card κ + card κ' + card μ)) * (addLeCard w A' * addLeCard w fun α => A α ∘ .inl)

def PrimesSupportCondition : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ elimPadicNorm w y * a w ≤ evalNeTop (surjectiveIffValuation w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def EtaleCoordinatesDerivationCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.CardNatAbsCondition g →
  X.LinearIndependentCondition g v → card κ ≤ X.s ∧ (∀ a f, AlgOfSize g X.y f → AlgOfSize (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, AlgOfSize g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, AlgOfSize (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, AlgOfSize g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.LinearIndependentCondition (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def EtaleCoordinatesPrimesCondition_4 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g v →
    (∀ w, 0 < X.matrixDet_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) ∧ matrixDet_2 v f ≠ 0 ∧
        X.matrixDet_6 E Φ v w = elimPadicNorm w (X.z.val (matrixDet_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) → elimPadicNorm w (X.z.val (matrixDet_2 v f)) ≤ X.matrixDet_6 E Φ v w) ∧
    (Function.support fun w => Real.log (X.matrixDet_6 E Φ v w)).Finite ∧ |X.integralIdentity E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.LinearIndependentCondition g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.integralIdentity E Φ v' = X.integralIdentity E Φ v

def SubmoduleSpanCondition_24 {X X' : EtaleCoordinates} (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def EtaleCoordinatesDerivationCondition_4 : Prop := ∀ (X X' : EtaleCoordinates) (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.LinearIndependentCondition g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.LinearIndependentCondition (g + 1) v' ∧ SubmoduleSpanCondition_24 ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.SubmoduleSpanCondition_7 g v → ArithmeticCondition_18 (Submodule.span X'.K (Set.range v')))

def EtaleCoordinatesPrimesCondition_8 : Prop := ∀ (X X' : EtaleCoordinates) (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.IntermediateFieldValMaskMaskData g (G g) J → X'.IntermediateFieldValMaskMaskData g' (G g') J → X.CharZeroCondition_2 g Φ → X'.CharZeroCondition_2 g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.LinearIndependentCondition g v → X'.LinearIndependentCondition g' v' → SubmoduleSpanCondition_24 ε v v' → X.integralIdentityCoeffIdentity E Φ v ≤ X'.integralIdentityCoeffIdentity E Φ' v' + G g'

def EtaleCoordinatesDerivationCondition_10 : Prop := ∀ (X : EtaleCoordinates) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.CardNatAbsCondition g → X.LinearIndependentCondition g v → n ≤ g → (∀ i, AlgOfSize g X.y (f i) ∧ AlgOfSize g X.y (γ i)) →
  ArithmeticCondition_18 (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.LinearIndependentCondition (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    ArithmeticCondition_18 (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, aevalInProof_2 f γ (b (.inl x)) = 0) ∧
    aevalInProof_2 f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, aevalInProof_2 f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => aevalInProof_2 f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def EtaleCoordinatesPrimesCondition_5 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J →
  X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g b → n ≤ g → (∀ i, AlgOfSize g X.y (f₀ i) ∧ AlgOfSize g X.y (γ₀ i)) → t ≠ 0 →
  ArithmeticCondition_18 (Submodule.span X.K (Set.range b)) → (∀ x, aevalInProof_2 f₀ γ₀ (b (.inl x)) = 0) →
  aevalInProof_2 f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, aevalInProof_2 f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => aevalInProof_2 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, aevalInProof_2 f γ (b x) = aevalInProof_2 f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k) ∧ AlgOfSize g X.y (γ k) ∧ elimPadicNorm w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.integralIdentity E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.integralIdentity E Φ b + G g

def BoundCondition_2 : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, elimPadicNorm w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def LogCardCondition_2 : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (S : Finset X.K), X.CardNatAbsCondition g → FormsNcardCondition g X.y S →
  ∃ Φ, X.CharZeroCondition_2 (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def LiftCondition_110 : Prop := ∀ G G', Lift G G' → AbsoluteValueMatrixCondition_12 G'
def LiftCondition_104 : Prop := ∀ G G', Lift G G' → AbsoluteValueMatrixCondition_12 G →
  AbsoluteValueInlCondition_3 G' ∧ AbsoluteValueInlCondition_5 G' ∧ AbsoluteValueInlCondition_4 G'
def LiftCondition_53 : Prop := NumberFieldPlaceCondition → PrimesSupportCondition
def LiftLifCondition : Prop := CharZeroIntermediateFieldCondition_6 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SizeCalculus.MatrixMvPolynomialCondition_2 G → EtaleCoordinatesDerivationCondition G'
def LiftCondition_107 : Prop := NumberFieldPlaceCondition → CharZeroIntermediateFieldCondition_6 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G →
  EtaleCoordinatesDerivationCondition G → EtaleCoordinatesPrimesCondition_4 G'
def LiftCondition_16 : Prop := CharZeroIntermediateFieldCondition_6 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → EtaleCoordinatesDerivationCondition_4
def LiftCondition_54 : Prop := CharZeroIntermediateFieldCondition_6 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → PrimesSupportCondition → ∀ G G', Lift G G' →
  SizeCalculus.ModelCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesPrimesCondition_4 G → AbsoluteValueInlCondition_4 G → EtaleCoordinatesPrimesCondition_8 G'
def LiftBoundConditionCondition_3 : Prop := CharZeroIntermediateFieldCondition_6 → CharZeroDerivationCondition_3 → CharZeroSubmoduleCondition_3 → ∀ G G', Lift G G' →
  SizeCalculus.ModelCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesDerivationCondition_10 G'
def LiftBoundConditionCondition_2 : Prop := NumberFieldPlaceCondition → PrimesSupportCondition → CharZeroDerivationCondition_3 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesPrimesCondition_4 G → AbsoluteValueInlCondition_3 G → AbsoluteValueInlCondition_5 G → EtaleCoordinatesPrimesCondition_5 G'
def BoundConditionDerivationCondition : Prop := NumberFieldPlaceCondition → BoundCondition_2
def DerivationConditionLiftCondition : Prop := ∀ G, EtaleCoordinatesPrimesCondition_8 G → DerivationCondition_6 G
def LiftBoundConditionCondition : Prop := NumberFieldPlaceCondition → PrimesMatrixCondition_4 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → EtaleCoordinatesDerivationCondition G →
  EtaleCoordinatesPrimesCondition_4 G → SubmoduleCondition_12 G'
def BoundConditionCondition : Prop := EtaleCoordinatesValuationCondition → EtaleCoordinatesDerivationCondition_4 → BoundCondition_2 → LogCardCondition_2 → ∀ G G₁ H G',
  LiftCondition_17 G G₁ H G' → SizeCalculus.ModelCondition G → NumberFieldQuotOfSizeCondition G → DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesPrimesCondition_4 G →
  EtaleCoordinatesDerivationCondition_10 G → EtaleCoordinatesPrimesCondition_8 G → EtaleCoordinatesPrimesCondition_5 G → EtaleCoordinatesCardCondition G₁ H → EtaleCoordinatesPrimesCondition_3 G G'

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
