module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.Subst
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants Arithmetic.V.SpaceAnalyticAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (NumberFieldPlaceCondition)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs existsSubalgebraAlgebraicIndependent ArithmeticCondition_75 CharZeroDerivationCondition_5 CharZeroDerivationCondition_8)
open Fintype (card)
variable (G : ℕ → ℕ)

def EtaleCoordinatesDerivationCondition_9 : Prop := ∀ (X : EtaleCoordinates) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.IntermediateFieldValMaskMaskData g (G e) J → X.SubmoduleSpanCondition_7 g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.LinearIndependentCondition (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.CharZeroCondition_2 e Φ → X.MatrixDetCondition_6 E Φ v Λ → X.MatrixDetCondition_6 E Φ v' Λ

def CharZeroDerivationCondition_24 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), ArithmeticCondition_75 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => matrixNeNatAbs (v ∘ a b) (x l)).det ≠ 0

def EtaleCoordinatesDerivationCondition_5 : Prop := ∀ (X : EtaleCoordinates) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.CardNatAbsCondition g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize g X.y (u a (X.T i))) → AlgOfSize g X.y x →
    AlgOfSize (G g) X.y (matrixNeNatAbs u x)

def EtaleCoordinatesDerivationCondition_12 : Prop := ∀ (X : EtaleCoordinates) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CardNatAbsCondition g →
  X.LinearIndependentCondition g v → k ≤ g → X.AlgebraicIndependentCondition (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, ArithmeticCondition_75 v (existsSubalgebraAlgebraicIndependent (k := k) (X.T ∘ i))

def EtaleCoordinatesDerivationCondition_7 : Prop := ∀ (X : EtaleCoordinates) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CardNatAbsCondition g → X.LinearIndependentCondition g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, AlgOfSize (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ Bounded (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b)

def EtaleCoordinatesDerivationCondition_2 : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : EtaleCoordinates) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.LinearIndependentCondition g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, elimPadicNorm w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b)) = 0

def EtaleCoordinatesPrimesCondition_2 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g v →
    X.MatrixDetCondition_6 E Φ v Λ → X.integralIdentity E Φ v ≤ r * Λ + G r

def EtaleCoordinatesPrimesCondition_9 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g v → FormsNcardCondition g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.CharZeroCondition_2 (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, elimPadicNorm w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        elimPadicNorm w (X.z.val (matrixNeNatAbs (fun j => ∑ b, c (a j) b • v b) x)) * X.matrixDet_6 E Φ v w ^ 2 ^ m ≤
          X.matrixDet_6 E Φ' v w ^ 2 ^ m

def CharZeroPointCondition_5 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : PointImpl K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, matrixNeNatAbs (v ∘ a) h ∈ z.A ∧ (∀ j b, matrixNeNatAbs (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, matrixNeNatAbs (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (matrixNeNatAbs (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (matrixNeNatAbs (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (matrixNeNatAbs (v ∘ a) (x l))

def EtaleCoordinatesPrimesCondition_7 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J →
  X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.MatrixDetCondition_6 E Φ v (-Λ) →
  (∀ w b, elimPadicNorm w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.CharZeroCondition_2 (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.integralIdentity E Φ' v - X.integralIdentity E Φ v) + G g

def EtaleCoordinatesAlgOfSizeCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ), X.CardNatAbsCondition g →
  (∀ ξ : Fin X.s → X.K, (∀ i, AlgOfSize g X.y (ξ i)) → matrixDet_2 X.D ξ ≠ 0 → ∃ D, ArithmeticCondition_45 X.κ D ξ ∧ X.LinearIndependentCondition (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, AlgOfSize g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, DerivationCharZeroTheory.DetIdentityCondition X.κ D t ∧ X.LinearIndependentCondition (G g) D

def EtaleCoordinatesDerivationCondition_11 : Prop := ∀ (X : EtaleCoordinates) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.CardNatAbsCondition g → b + r = X.s → DerivationCharZeroTheory.DetIdentityCondition X.κ D t → X.LinearIndependentCondition g D → X.LinearIndependentCondition g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ AlgOfSize (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), ArithmeticCondition_45 X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ intermediateFieldInProof_19 X.κ t) →
        (matrixDet_2 D τ * matrixDet_2 v (ξ ∘ B')) ^ 2 = (Δ * matrixDet_2 X.D ξ * matrixDet_2 (D' ∘ B) τ) ^ 2

open Classical in
def logElim (X : EtaleCoordinates) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (elimPadicNorm w (X.z.val (matrixDet_2 D τ))) -
    w.elim 0 fun q => if ∃ k, elimPadicNorm w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def EtaleCoordinatesDerivationCondition_8 : Prop := ∀ (X : EtaleCoordinates) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.DisjointSubgroupEquivCondition G g J → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) →
  DerivationCharZeroTheory.DetIdentityCondition X.κ D t → (∀ w, matrixDet_2 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ intermediateFieldInProof_19 X.κ t ∧ AlgOfSize g X.y (τ w k)) →
    (Function.support fun w => logElim X D (τ w) w).Finite ∧ ∑ᶠ w, logElim X D (τ w) w ≤ J / (g + 1)

def EtaleCoordinatesPrimesCondition_10 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → DerivationCharZeroTheory.DetIdentityCondition X.κ D t → X.LinearIndependentCondition g D →
  X.LinearIndependentCondition g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, matrixDet_2 D τ ≠ 0 ∧
    (∀ k, τ k ∈ intermediateFieldInProof_19 X.κ t ∧ AlgOfSize (G g) X.y (τ k)) ∧
      Real.log (X.matrixDet_6 E Φ X.D w) + Real.log (elimPadicNorm w Δ) ≤ Real.log (X.matrixDet_6 E Φ v w) + logElim X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def LiftProCondition : Prop := CharZeroIntermediateFieldCondition_6 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G →
  EtaleCoordinatesDerivationCondition_9 G'
def LiftCondition_117 : Prop := CharZeroDerivationCondition_8 → CharZeroDerivationCondition_24
def LiftCondition_112 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.ModelCondition G → EtaleCoordinatesDerivationCondition_5 G'
def LiftCondition_122 : Prop := CharZeroIntermediateFieldCondition_6 → CharZeroDerivationCondition_24 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  EtaleCoordinatesDerivationCondition_5 G → EtaleCoordinatesDerivationCondition_12 G'
def LiftCondition_99 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesDerivationCondition_7 G'
def LiftCondition_19 : Prop := ∀ G G', Lift G G' → DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesDerivationCondition_7 G → EtaleCoordinatesDerivationCondition_2 G'
def LiftCondition_111 : Prop := NumberFieldPlaceCondition → PrimesSupportCondition → ∀ G G', Lift G G' → EtaleCoordinatesPrimesCondition_4 G → EtaleCoordinatesPrimesCondition_2 G'
def LiftCondition_49 : Prop := NumberFieldPlaceCondition → LogCardCondition_2 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G →
  EtaleCoordinatesPrimesCondition_4 G → EtaleCoordinatesDerivationCondition_5 G → EtaleCoordinatesPrimesCondition_9 G'
def LiftCondition_102 : Prop := NumberFieldPlaceCondition → CharZeroPointCondition_5 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G →
  EtaleCoordinatesPrimesCondition_4 G → EtaleCoordinatesDerivationCondition_5 G → EtaleCoordinatesPrimesCondition_9 G → EtaleCoordinatesPrimesCondition_7 G'
def LiftCondition_45 : Prop := CharZeroDerivationCondition_24 → ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → EtaleCoordinatesPrimesCondition_4 G →
  EtaleCoordinatesDerivationCondition_5 G → EtaleCoordinatesDerivationCondition_9 G → EtaleCoordinatesDerivationCondition_12 G → EtaleCoordinatesDerivationCondition_2 G → EtaleCoordinatesPrimesCondition_2 G → EtaleCoordinatesPrimesCondition_7 G →
  DerivationLamCondition G'
def LiftHeightTransferCondition_3 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → CharZeroIntermediateFieldCondition_6 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → EtaleCoordinatesAlgOfSizeCondition G'
def LiftHeightTransferCondition_2 : Prop := CharZeroIntermediateFieldCondition_6 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → EtaleCoordinatesDerivationCondition_11 G'
def LiftHeightTransferCondition_4 : Prop := EtaleCoordinatesValuationCondition → DualCondition_2 → CharZeroInfinitePlaceCondition → FinitePlacePrimesCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  DerivationValuationCondition G → HeightTransferImpl.CharZeroAlgebraicIndependent G → TopologicalSpaceENNRealCondition.EtaleCoordinatesAlgebraicCondition G → SizedCardCondition G → EtaleCoordinatesDerivationCondition_8 G'
def LiftHeightTransferCondition_5 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → EtaleCoordinatesDerivationCondition G → EtaleCoordinatesPrimesCondition_4 G →
  EtaleCoordinatesAlgOfSizeCondition G → EtaleCoordinatesDerivationCondition_11 G → HeightTransferImpl.EtaleCoordinatesDerivationCondition_6 G → EtaleCoordinatesPrimesCondition_10 G'
def LiftCondition_10 : Prop := EtaleCoordinatesValuationCondition → NumberFieldPlaceCondition → ∀ G G', Lift G G' → DerivationValuationCondition G → EtaleCoordinatesPrimesCondition_4 G → EtaleCoordinatesAlgOfSizeCondition G →
  EtaleCoordinatesDerivationCondition_8 G → EtaleCoordinatesPrimesCondition_10 G → DerivationCondition_2 G'

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
