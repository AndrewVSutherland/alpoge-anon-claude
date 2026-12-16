module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open NumberField Module AbcStatement Filter Matrix Height

def UltrafilterNumberFieldCondition_3 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (rationalInProof_8 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ) (𝔸 : UltrafilterNumberFieldFieldCharData U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : rationalInProof_8.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (rationalInProof_8.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial rationalInProof_8.L, g.Monic ∧ g.eval₂ j x = 0

structure PairFramesUltrafilterValuesData (P : Pair) (𝒰 : CharZeroCondition.FramesImpl P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : UltrafilterNumberFieldFieldCharData U J F
  ι : P.K →+* 𝔸.L
  largeImpl : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    infinitePlaceMult (fun β => 𝔸.val i (ι (P.matrixDet (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] PairFramesUltrafilterValuesData.field PairFramesUltrafilterValuesData.numberField

def PairFramesCondition_4 : Prop := ∀ (P : Pair) (𝒰 : CharZeroCondition.FramesImpl P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (PairFramesUltrafilterValuesData P 𝒰 d ε)

structure TowerConstantsImpl (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  isAlgebraicAdjoin : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def ArithmeticCondition_111 {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def InfinitePlaceFinitePlaceCondition {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, ArithmeticCondition_111 ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    ArithmeticCondition_111 ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def CharZeroTowerConstantsCondition : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : TowerConstantsImpl K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      InfinitePlaceFinitePlaceCondition N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def EtaleCoordinatesCharZeroCondition_2 : Prop := ∀ (P : Pair) (𝒰 : CharZeroCondition.FramesImpl P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : TowerConstantsImpl K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', infinitePlaceMult (fun β => z.val (ι (P.matrixDet (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          infinitePlaceMult (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def ExpPrimesCondition {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def EtaleCoordinatesPrimesCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ExpPrimesCondition (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.coeffIdentity_2 X.D f) a)

def NumberFieldFinitePlaceCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def AbsoluteValueMatrixCondition_2 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def NumberFieldMatrixCondition_12 : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → ExpPrimesCondition E Λ f m →
    (∀ β k, InfinitePlaceFinitePlaceCondition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, infinitePlaceMult j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def EtaleCoordinatesCharZeroCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : FieldCharZeroCharZeroData 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstantsImpl X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def DualConditionLiftConditionCondition_6 : Prop := ContinuousDifferentiableAtCondition.NumberFieldAlgebraMapCondition → ContinuousDifferentiableAtCondition.DerivationValuationCondition → UltrafilterNumberFieldCondition_3
def DualConditionLiftConditionCondition_5 : Prop := SpaceAnalyticAtCondition.CharZeroIntermediateFieldCondition_38 → CharZeroTowerConstantsCondition
def DualConditionLiftCondition_2 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_35 → CharZeroIntermediateFieldCondition_11 →
  CharZeroCondition.NumberFieldAbsoluteValueCondition_2 → EtaleCoordinatesCharZeroCondition_2
def LiftCondition_43 : Prop :=
  ContinuousDifferentiableAtCondition.DerivationValuationCondition → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → PlaceDeterminants.EtaleCoordinatesCardCondition → CharZeroCondition_6 → EtaleCoordinatesPrimesCondition
def ArithmeticCondition_55 : Prop := NumberFieldFinitePlaceCondition_4 → AbsoluteValueMatrixCondition_2 → NumberFieldMatrixCondition_12
def DualConditionLiftCondition : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → FieldRangeSubfieldCondition → EtaleCoordinatesCharZeroCondition
def ArithmeticCondition_551 : Prop := UltrafilterNumberFieldCondition → ContinuousDifferentiableAtCondition.DerivationValuationCondition → ContinuousDifferentiableAtCondition.UltrafilterNumberFieldCondition_2 → UltrafilterNumberFieldCondition_3 → EtaleCoordinatesCharZeroCondition →
  EtaleCoordinatesCharZeroCondition_2 → CharZeroTowerConstantsCondition → EtaleCoordinatesPrimesCondition → NumberFieldMatrixCondition_12 → PairFramesCondition_4
def TowerConditionTowerCondition : Prop := UltrafilterNumberFieldCondition → ContinuousDifferentiableAtCondition.DerivationValuationCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_13 → CharZeroCondition.NumberFieldLogHeightCondition_5 →
  CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → PairFramesCondition_4 → ∀ d, PairNumberFieldCondition_2 {d} fun C L => L + C

theorem framesAmbient (dual : DualCondition_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (contraction : CharZeroIntermediateFieldCondition_11)
    (valuationConditionIff : UniformCondition_4) (ambientImpl : UltrafilterNumberFieldCondition) (fderivIdentity_2 : FieldRangeSubfieldCondition) (free : CharZeroCondition_6)
    (rootInProof : ContinuousDifferentiableAtCondition.NumberFieldAlgebraMapCondition) (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition) (points : ContinuousDifferentiableAtCondition.UltrafilterNumberFieldCondition_2)
    (constants : ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_35) (adjoin : PlaceDeterminants.EtaleCoordinatesCardCondition) (bound : SpaceAnalyticAtCondition.CharZeroIntermediateFieldCondition_38)
    (compare : CharZeroCondition.NumberFieldAbsoluteValueCondition_2) (mvPolynomialDistinct : CharZeroCondition.CharZeroIntermediateFieldCondition_13) (coordinate : CharZeroCondition.NumberFieldLogHeightCondition_5)
    (le : CharZeroCondition.NumberFieldInfinitePlaceCondition_2) (maximalIdealEqLog : NumberFieldFinitePlaceCondition_4) (rankOne : AbsoluteValueMatrixCondition_2) (isAlgebraicAdjoin : DualConditionLiftConditionCondition_6)
    (expansion : DualConditionLiftConditionCondition_5) (expansionInProof_2 : DualConditionLiftCondition_2) (pole : LiftCondition_43) (sum : ArithmeticCondition_55)
    (towerImpl : DualConditionLiftCondition) (contradiction : ArithmeticCondition_551) (frames : TowerConditionTowerCondition) : PairCondition_3 :=
  valuationConditionIff (frames ambientImpl values mvPolynomialDistinct coordinate le
    (contradiction ambientImpl values points (isAlgebraicAdjoin rootInProof values) (towerImpl dual ext fderivIdentity_2)
      (expansionInProof_2 dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum maximalIdealEqLog rankOne)))

end Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
