module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev AlgebraicClosureCarrier : Type := AlgebraicClosure ℚ

structure FieldPointAbsoluteValueStrictData where
  v : Valuation AlgebraicClosureCarrier ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def natDegreeIdentity (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def BijectiveOfRealCondition (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def IsIntegralAlgebraMapCondition (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def ContinuousOnPtsCondition (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def CoeffSubfieldCondition (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ}

structure ArithmeticCondition_4 (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : AlgebraicClosureCarrier), (S : Set F) ⊆ K ∧ algebraMap AlgebraicClosureCarrier F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure OrthonormalCondition (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : BijectiveOfRealCondition AlgebraicClosureCarrier T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D AlgebraicClosureCarrier F f = ∑ i, a i • KaehlerDifferential.D AlgebraicClosureCarrier F (T i)

structure ValuationPlaceFrameData (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : ArithmeticCondition_4 s v
  frame : OrthonormalCondition v T
  algebraicIndependentIdentity : ContinuousOnPtsCondition s.v v T
  mvPolynomialInProof_17 : CoeffSubfieldCondition v T
  etale : ∃ y, IsIntegralAlgebraMapCondition (adjoin AlgebraicClosureCarrier (Set.range T)) v y

def ArithmeticConditionCondition (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄AlgebraicClosureCarrier]) (t : ℝ≥0) : Prop :=
  ArithmeticCondition_4 s v ∧ ∃ T ψ, OrthonormalCondition v T ∧ ω = natDegreeIdentity AlgebraicClosureCarrier ψ T ∧ v ψ = t

def valuationInProof_3 (s : FieldPointAbsoluteValueStrictData) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t), t

def IsCompositumAlgebraMapCondition_2 {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra AlgebraicClosureCarrier F₁] [Algebra AlgebraicClosureCarrier F₂] (i₁ : F₁ →ₐ[AlgebraicClosureCarrier] F)
    (i₂ : F₂ →ₐ[AlgebraicClosureCarrier] F) : Prop := IsCompositum (algebraMap AlgebraicClosureCarrier F₂) (algebraMap AlgebraicClosureCarrier F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def LinearIndependentAdjoinCondition {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)] (i : ∀ j, E j →ₐ[AlgebraicClosureCarrier] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent AlgebraicClosureCarrier x →
      LinearIndependent (adjoin AlgebraicClosureCarrier (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def ArithmeticAbelianHeightsCondition_48 (P : ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F], FieldPointAbsoluteValueStrictData → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] s v, P F s v

def ArithmeticAbelianHeightsCondition_35 (P : ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] [Algebra E F]
    [IsScalarTower AlgebraicClosureCarrier E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] [Algebra E F] [IsScalarTower AlgebraicClosureCarrier E F], P E F

def CharZeroAlgebraMapCondition : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, natDegreeIdentity L (φ j) (x j) = 0 → ∑ j, natDegreeIdentity L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, BijectiveOfRealCondition L T) →
      ∑ j, natDegreeIdentity L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, natDegreeIdentity L (φ j) (x j) = 0)

def CharZeroMatrixCondition : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → natDegreeIdentity L φ f = natDegreeIdentity L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ natDegreeIdentity L 1 T ≠ 0) ∧
  (BijectiveOfRealCondition L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = natDegreeIdentity L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → BijectiveOfRealCondition L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def ArithmeticAbelianHeightsCondition_24 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)]
  (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (i : ∀ j, E j →ₐ[AlgebraicClosureCarrier] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, BijectiveOfRealCondition AlgebraicClosureCarrier (x j)) →
  (∀ j, natDegreeIdentity AlgebraicClosureCarrier (φ j) (x j) = natDegreeIdentity AlgebraicClosureCarrier (ψ j) (f j)) →
    natDegreeIdentity AlgebraicClosureCarrier (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      natDegreeIdentity AlgebraicClosureCarrier (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def IsAlgebraicValuationCondition_3 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def ValuationIsCompositumCondition : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), IsCompositum a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def ConeCondition_2 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, ContinuousOnPtsCondition u v T

def PrimeIsPrimitiveRootCondition : Prop := ∀ s : FieldPointAbsoluteValueStrictData, ArithmeticCondition_4 s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : AlgebraicClosureCarrier), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def ValuationAdjoinCondition : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), ArithmeticCondition_4 s u → adjoin E (Set.range T) = ⊤ → ContinuousOnPtsCondition u v T → ArithmeticCondition_4 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def ValuationComapCondition_3 : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  ArithmeticCondition_4 s (v.comap (algebraMap E F)) → IsIntegralAlgebraMapCondition E v y → ArithmeticCondition_4 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def ValuationComapCondition_2 : Prop := (ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  ArithmeticCondition_4 s (v.comap (algebraMap E F)) → IsIntegralAlgebraMapCondition E v y → OrthonormalCondition (v.comap (algebraMap E F)) T →
    OrthonormalCondition v (algebraMap E F ∘ T)) ∧ ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin AlgebraicClosureCarrier (Set.range T) = ⊤ → ContinuousOnPtsCondition s.v v T → OrthonormalCondition v T

def ArithmeticConditionCondition_5 : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  ArithmeticCondition_4 s v → OrthonormalCondition v T → ContinuousOnPtsCondition s.v v T

def ArithmeticAbelianHeightsCondition_18 : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  BijectiveOfRealCondition AlgebraicClosureCarrier T → ContinuousOnPtsCondition s.v v T → ∃ T' : Fin g → F, BijectiveOfRealCondition AlgebraicClosureCarrier T' ∧ ContinuousOnPtsCondition s.v v T' ∧ CoeffSubfieldCondition v T'

def AdjoinRangeCondition_6 : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  ArithmeticCondition_4 s v → BijectiveOfRealCondition AlgebraicClosureCarrier T → CoeffSubfieldCondition v T → ∃ y, IsIntegralAlgebraMapCondition (adjoin AlgebraicClosureCarrier (Set.range T)) v y

def ArithmeticConditionCondition_2 : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, ArithmeticCondition_4 s v → BijectiveOfRealCondition AlgebraicClosureCarrier T → ContinuousOnPtsCondition s.v v T → ∃ T' : Fin g → F, ValuationPlaceFrameData s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄AlgebraicClosureCarrier]) t, ArithmeticConditionCondition s v ω t → (∃ T ψ, ValuationPlaceFrameData s v T ∧ ω = natDegreeIdentity AlgebraicClosureCarrier ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = natDegreeIdentity AlgebraicClosureCarrier φ f → t ≤ v φ

def ValuationAlgebraMapCondition_2 : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : AlgebraicClosureCarrier),
  ValuationPlaceFrameData s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → AlgebraicClosureCarrier),
    ArithmeticCondition_4 s v' ∧ OrthonormalCondition v' (fun i => (T i - algebraMap AlgebraicClosureCarrier F (t i)) / algebraMap AlgebraicClosureCarrier F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap AlgebraicClosureCarrier F a) ≤ s.v c

def IndicatorIdentitySubmoduleZModLink : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : AlgebraicClosureCarrier) (R : ℝ≥0),
  ArithmeticCondition_4 s v → CoeffSubfieldCondition v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : AlgebraicClosureCarrier) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap AlgebraicClosureCarrier F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def UpdateCondition : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), ValuationPlaceFrameData s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, OrthonormalCondition v (Function.update T i u)

def ValuationFinrankCondition : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : AlgebraicClosureCarrier) (σ : F ≃ₐ[E] F), finrank E F = s.p → ArithmeticCondition_4 s (v.comap (algebraMap E F)) →
  OrthonormalCondition (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap AlgebraicClosureCarrier F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap AlgebraicClosureCarrier F ζ * z → ArithmeticCondition_4 s v ∧
    OrthonormalCondition v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap AlgebraicClosureCarrier F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < valuationInProof_3 s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def ValuationCondition_6 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra AlgebraicClosureCarrier F₁] [Algebra AlgebraicClosureCarrier F₂]
  [Algebra AlgebraicClosureCarrier F] (i₁ : F₁ →ₐ[AlgebraicClosureCarrier] F) (i₂ : F₂ →ₐ[AlgebraicClosureCarrier] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), IsCompositumAlgebraMapCondition_2 i₁ i₂ → ArithmeticCondition_4 s v₁ → ValuationPlaceFrameData s v₂ T → ∃ v : Valuation F ℝ≥0, ArithmeticCondition_4 s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def PrimeFinrankCondition : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (s : FieldPointAbsoluteValueStrictData) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * valuationInProof_3 s φ x ≤ valuationInProof_3 s (algebraMap E F φ) (algebraMap E F ∘ x)

def ArithmeticAbelianHeightsCondition_46 : Prop := ArithmeticAbelianHeightsCondition_35 fun E₁ F₁ _ _ _ _ _ _ => ArithmeticAbelianHeightsCondition_35 fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (i₁ : F₁ →ₐ[AlgebraicClosureCarrier] F) (i₂ : F₂ →ₐ[AlgebraicClosureCarrier] F) (s : FieldPointAbsoluteValueStrictData) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[AlgebraicClosureCarrier] F) (y : F)
  (ζ : AlgebraicClosureCarrier), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → IsCompositumAlgebraMapCondition_2 i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap AlgebraicClosureCarrier F ζ * (σ y * τ y) → s.v l * (valuationInProof_3 s φ₁ x₁ * valuationInProof_3 s φ₂ x₂) ≤
    valuationInProof_3 s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * valuationInProof_3 s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def ValuationComapCondition : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), BijectiveOfRealCondition AlgebraicClosureCarrier x → BijectiveOfRealCondition AlgebraicClosureCarrier T → ContinuousOnPtsCondition s.v v T →
    ∃ T' : Fin g → E, BijectiveOfRealCondition AlgebraicClosureCarrier T' ∧ ContinuousOnPtsCondition s.v (v.comap (algebraMap E F)) T'

def ValuationCondition_23 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)]
  (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (i : ∀ j, E j →ₐ[AlgebraicClosureCarrier] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : FieldPointAbsoluteValueStrictData)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, BijectiveOfRealCondition AlgebraicClosureCarrier (x j)) →
    valuationInProof_3 s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, valuationInProof_3 s (φ j) (x j)

def ContinuousEtaleCoordinatesCondition : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] (s : FieldPointAbsoluteValueStrictData) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : AlgebraicClosureCarrier, c ≠ 0 → valuationInProof_3 s (algebraMap AlgebraicClosureCarrier E c * φ) x = s.v c * valuationInProof_3 s φ x) ∧
    ∀ j : E ≃ₐ[AlgebraicClosureCarrier] F, valuationInProof_3 s (j φ) (j ∘ x) = valuationInProof_3 s φ x

end Arithmetic.AbelianHeights.Dual
