module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates
public import P.EffectiveVojtaInequality.UltrafilterFrames.TowerConstants

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open Fintype (card)
variable (G : ℕ → ℕ)

def CharZeroAlgebraicIndependent : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ), card E.τ ≤ g →
  {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ G g

def PolynomialCardCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, AlgOfSize g E.y (P.coeff k)) → P.eval x = 0 → AlgOfSize (G g) E.y x

def FamAlgOfSizeCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.FamImpl g c →
  AlgOfSize g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, AlgOfSize (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def AlgOfSizeStrictCondition (E : FieldCharZeroCharZeroQuotData) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, AlgOfSize g E.y f → ValuationStrictCondition O strict D f

def IsAlgClosedValuationSubringCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.FamImpl g c → ∀ strict D, AlgOfSizeStrictCondition E O strict D (gen c) (G g) →
    AlgOfSizeStrictCondition E O strict D {x | IsAlgebraic (gen c) x} g

def IsAlgClosedFamCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.FamImpl g c → f ∈ gen c → f ≠ 0 → AlgOfSize g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ FormsNcardCondition (G g) E.y R ∧
      AlgOfSize (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def IsAlgClosedValuationSubringCondition_4 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.FamImpl g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    AlgOfSizeStrictCondition E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ AlgOfSizeStrictCondition E O strict D' (gen c) g

def IsAlgClosedValuationSubringCondition_7 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.FamImpl g c → ∀ strict D, AlgOfSizeStrictCondition E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ AlgOfSizeStrictCondition E O strict D' Set.univ g

def FamValuationSubringCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.FamImpl g a → E.FamImpl g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : PointImpl E.K F) (w : AbsoluteValue F ℝ), AlgOfSizeCondition (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ evalNeTop w (G g) * w (z.val (b k))

def EtaleCoordinatesDerivationCondition_6 : Prop := ∀ (X : EtaleCoordinates) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.IntermediateFieldValMaskMaskData g (G g) J → ArithmeticCondition_45 X.κ D ξ → X.LinearIndependentCondition g D → (∀ i, AlgOfSize g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ intermediateFieldInProof_19 X.κ t ∧ AlgOfSize (G g) X.y (τ k)) ∧ 1 ≤ G g * elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) τ)) ∧
      ((∀ i, elimPadicNorm w (X.z.val (ξ i)) = 1) →
        1 < elimPadicNorm w (X.z.val (matrixDet_2 (D ∘ B) τ)) ∨ ∀ k, elimPadicNorm w (X.z.val (τ k)) = 1)

def ArithmeticHeightTransferCondition (X : EtaleCoordinates) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : TowerConstantsImpl X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def EtaleCoordinatesCharZeroCondition_3 : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstantsImpl X.K K₁ X.s), X.CardNatAbsCondition g → ArithmeticHeightTransferCondition X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ FormsNcardCondition (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K₁ F),
      AlgOfSizeCondition (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) x →
      InfinitePlaceFinitePlaceCondition N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def AbsoluteValueUpdateCondition : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def LiftCondition_25 : Prop := ∀ G G', Lift G G' → CharZeroAlgebraicIndependent G'
def LiftCondition_7 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PolynomialCardCondition G'
def LiftCondition_67 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamAlgOfSizeCondition_2 G'
def LiftCondition_106 : Prop := CharZeroValuationSubringCondition_2 → ValuationSubringMultisetCondition → CharZeroIsAlgClosedCondition_40 → ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.ModelCondition G →
  PolynomialCardCondition G → FamAlgOfSizeCondition_2 G → IsAlgClosedValuationSubringCondition G'
def LiftCondition_75 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PolynomialCardCondition G → IsAlgClosedFamCondition G'
def LiftCondition_123 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → PolynomialCardCondition G →
  IsAlgClosedFamCondition G → IsAlgClosedValuationSubringCondition_4 G'
def LiftProCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → IsAlgClosedValuationSubringCondition G → IsAlgClosedValuationSubringCondition_4 G → IsAlgClosedValuationSubringCondition_7 G'
def LiftCondition_30 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamAlgOfSizeCondition G → FamValuationSubringCondition G'
def LiftCondition_124 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroDerivationCondition_2 → AbsoluteValueUpdateCondition →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → IsAlgClosedValuationSubringCondition_7 G → FamValuationSubringCondition G → EtaleCoordinatesDerivationCondition_6 G'
def LiftCondition_90 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroDerivationCondition_2 → AbsoluteValueUpdateCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  CharZeroAlgebraicIndependent G → IsAlgClosedValuationSubringCondition G → FamValuationSubringCondition G → EtaleCoordinatesCharZeroCondition_3 G'

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
