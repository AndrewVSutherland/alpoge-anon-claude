import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition
import P.AbcPolynomialMethod.NumberFieldPlaces.NumberFieldPlaceCondition
import P.EffectiveVojtaInequality.SizeCalculusRules.Count
import P.AbcPolynomialMethod.TangentProximityBounds.SizedCharZeroCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

noncomputable section
namespace ExplicitBounds.JacobianCriterionHeights
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveLogDerivatives _root_.AbcStatement NumberField MvPolynomial Module Matrix Arithmetic.V.EffectiveForm
  PadicNormAbsoluteValueTheory
open PadicNormAbsoluteValueTheory.ZModPointsCondition (surjectiveIffValuation)
open Fintype (card)

def SubmonoidEtaleCoordinatesIsOpenData {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def AlgOfSizeCondition (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : Arithmetic.V.PointImpl K F) : Prop :=
  ∀ f, AlgOfSize e y f → f ∈ z.A

structure EtaleCoordinates : Type 1 extends FieldCharZeroCharZeroErrData where
  γ : Type
  ι : Type
  [primesInProof_27 : Fintype γ]
  [primesInProof_28 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : Arithmetic.V.PointImpl K ℚ
  isLocal : SubmonoidEtaleCoordinatesIsOpenData z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] EtaleCoordinates.primesInProof_27 EtaleCoordinates.primesInProof_28

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def eNNRealLeMetric (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace EtaleCoordinates
variable (X : EtaleCoordinates)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def CardNatAbsCondition (g : ℕ) : Prop :=
  EffectiveFormSteps.Field.IndepAlgebraicIndependentBaseRoot g X.toFieldCharZeroCharZeroErrData X.y X.c X.w

def EtaleCoordinatesCondition_2 (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def CharZeroCondition (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def SystemLeadCondition_3 (e : ℕ) (r : ℝ) : Prop := Exceptional e (X.z.val ∘ X.y) ∨ MvPolynomialTotalDegreeCondition_4 e r (X.z.val
    ∘ X.T)

def DisjointSubgroupEquivCondition (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.CardNatAbsCondition g ∧ X.EtaleCoordinatesCondition_2 g J ∧ ∃ g' ≥ g, X.CharZeroCondition (G g') J ∧ ¬ X.SystemLeadCondition_3 (G g) (J / (g' + 1))

def IntermediateFieldValMaskMaskData (g e : ℕ) (J : ℝ) : Prop := X.CardNatAbsCondition g ∧ X.EtaleCoordinatesCondition_2 g J ∧ X.CharZeroCondition e J ∧ AlgOfSizeCondition e X.y X.z

def CharZeroCondition_2 (g : ℕ) (Φ : Finset X.K) : Prop :=
  Arithmetic.V.EffectiveForm.Field.FormsNcardCondition g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def LinearIndependentCondition (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize g X.y (v a (X.T i))

def SubmoduleSpanCondition_7 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.LinearIndependentCondition g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def CharZeroCondition_4 (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → PadicNormAbsoluteValueTheory.elimPadicNorm w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def matrixDet_6 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  PadicNormAbsoluteValueTheory.addLeCard (PadicNormAbsoluteValueTheory.ZModPointsCondition.surjectiveIffValuation w)
      fun f : Φ => if X.CharZeroCondition_4 E w f then X.row v f else 0

def integralIdentity (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.matrixDet_6 E Φ v w)

def integralIdentityCoeffIdentity (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.integralIdentity E Φ X.D - X.integralIdentity E Φ v

def MatrixDetCondition_6 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.CharZeroCondition_4 E w f → ∀ a, PadicNormAbsoluteValueTheory.elimPadicNorm w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def BoundMatrixDetCondition (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k) ∧ PadicNormAbsoluteValueTheory.elimPadicNorm w (c k) ≤ bound (-Λ) w) ∧ matrixDet v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def AlgebraicIndependentCondition (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, AlgOfSize g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure EtaleCoordinatesCoordConstPrimesData (X X' : EtaleCoordinates) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize g X.y x → AlgOfSize g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def EtaleCoordinatesCoordConstPrimesData.DerivationCondition_7 {X X' : EtaleCoordinates} (ε : EtaleCoordinatesCoordConstPrimesData X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def EtaleCoordinatesDerivationCondition_3 (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : EtaleCoordinates) (ε : EtaleCoordinatesCoordConstPrimesData X X') (g₁ : ℕ), ε.DerivationCondition_7 ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.DisjointSubgroupEquivCondition G g₁ J
end EtaleCoordinates

variable (G G' : ℕ → ℕ)

def EtaleCoordinatesValuationCondition : Prop := ∀ (G G' : ℕ → ℕ) (X : EtaleCoordinates) (g g₁ k : ℕ) (J : ℝ), ValuationCondition G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.DisjointSubgroupEquivCondition G' g J → X.DisjointSubgroupEquivCondition G g₁ J

def DerivationValuationCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (J : ℝ), (X.DisjointSubgroupEquivCondition G g J → X.IntermediateFieldValMaskMaskData g g J) ∧
  (X.IntermediateFieldValMaskMaskData g (G g) J → ∀ f, AlgOfSize g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.Arithmetic.V.EffectiveLogDerivatives.EtaleCoordinatesCardCondition : Prop :=
  ∀ (X : EtaleCoordinates) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.DisjointSubgroupEquivCondition G' g J → X.EtaleCoordinatesDerivationCondition_3 G ω g (G' g) J

def SubmoduleCondition_12 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g v →
    X.BoundMatrixDetCondition E Φ v Λ ∨ X.MatrixDetCondition_6 E Φ v (Λ + G g)

def DerivationCondition_6 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ → X.CharZeroCondition_2 g Φ' →
    Φ ⊆ Φ' → X.LinearIndependentCondition g v → X.integralIdentityCoeffIdentity E Φ v ≤ X.integralIdentityCoeffIdentity E Φ' v + G g

def EtaleCoordinatesPrimesCondition_3 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.DisjointSubgroupEquivCondition G' g J → X.CharZeroCondition_2 g Φ → X.SubmoduleSpanCondition_7 g v →
    -(g * J) ≤ Λ → X.BoundMatrixDetCondition E Φ v Λ →
      ∃ (X' : EtaleCoordinates) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.DisjointSubgroupEquivCondition G g₁ J ∧ X'.CharZeroCondition_2 g₁ Φ' ∧ X'.SubmoduleSpanCondition_7 g₁ v' ∧
            X.integralIdentityCoeffIdentity E Φ v + min Λ (r * Λ) ≤ X'.integralIdentityCoeffIdentity E Φ' v' + J / (g + 1)

def DerivationLamCondition : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J → X.CharZeroCondition_2 g Φ →
    X.SubmoduleSpanCondition_7 g v → (∀ Φ', X.CharZeroCondition_2 (G g) Φ' → Φ ⊆ Φ' →
        X.MatrixDetCondition_6 E Φ' v (-(J / (g + 1)))) → X.AlgebraicIndependentCondition (G g) v

def DerivationCondition_2 : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.DisjointSubgroupEquivCondition G g J → X.CharZeroCondition_2 g Φ → X.LinearIndependentCondition g v →
    X.AlgebraicIndependentCondition g v → X.integralIdentityCoeffIdentity E Φ v ≤ eNNRealLeMetric E + J / (g + 1)

def EtaleCoordinatesPrimesCondition_6 (n : ℕ) : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.DisjointSubgroupEquivCondition G g J → X.CharZeroCondition_2 g Φ →
    X.SubmoduleSpanCondition_7 g v → X.integralIdentityCoeffIdentity E Φ v ≤ eNNRealLeMetric E + J / (g + 1)

def _root_.Arithmetic.V.EffectiveLogDerivatives.CharZeroCondition_6 (q : ℕ → Prop) : Prop :=
  ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.DisjointSubgroupEquivCondition G g J → X.CharZeroCondition_2 g Φ → X.MatrixDetCondition_6 E Φ X.D (eNNRealLeMetric E + J / (g + 1))

def MvPolynomialCardCondition_13 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), Arithmetic.V.EffectiveForm.TangentImpl ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, Arithmetic.V.EffectiveForm.matrixDet_3 x v (a w) ≠ 0) → (∀ w, Arithmetic.V.EffectiveForm.matrixDet_3
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        Arithmetic.V.infinitePlaceMult (Arithmetic.V.EffectiveForm.matrixDet_3 x v)
            (fun I s => x (I s)) a b → Exceptional (G g) (x ∘ .inl)

def LiftCondition_17 (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def lLeSubring (G : ℕ → ℕ) (b : ℕ) : ℕ := jump^[4 * b + 8] G b

def FilterConditionCondition_2 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G →
    DerivationValuationCondition G'
def LiftConditionSubmoduleCondition_2 : Prop := EtaleCoordinatesValuationCondition → ∀ n G G₁ H G', LiftCondition_17 G G₁ H G' → DerivationValuationCondition G → SubmoduleCondition_12 G →
  DerivationCondition_6 G → DerivationLamCondition G → DerivationCondition_2 G → EtaleCoordinatesPrimesCondition_3 G H → EtaleCoordinatesPrimesCondition_6 G n →
      EtaleCoordinatesPrimesCondition_6 G' (n + 1)
def LiftConditionSubmoduleCondition : Prop := EtaleCoordinatesValuationCondition → PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6 → ∀ n G G₁ H G',
  LiftCondition_17 G G₁ H G' → DerivationValuationCondition G → SubmoduleCondition_12 G → EtaleCoordinatesPrimesCondition_3 G H → EtaleCoordinatesPrimesCondition_6 G n →
    Arithmetic.V.EffectiveLogDerivatives.CharZeroCondition_6 G' (· ≤ n)
def ValuationConditionJumpCondition_2 : Prop := EtaleCoordinatesValuationCondition → ∀ G, ValuationCondition G → ValuationCondition (lLeSubring G) ∧ (∀ b, G b ≤ lLeSubring G b) ∧
  ((∀ n, Arithmetic.V.EffectiveLogDerivatives.CharZeroCondition_6 (jump^[4 * n + 4] G) (· ≤ n)) → ChainLiftValidData (lLeSubring G) fun G' =>
      Arithmetic.V.EffectiveLogDerivatives.CharZeroCondition_6 G' fun _ => True)
def PairConditionCondition_4 : Prop := ∀ e C, PairMvPolynomialCondition e C → PairCondition_3

end ExplicitBounds.JacobianCriterionHeights
