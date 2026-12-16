module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open NumberField Height Module AbcStatement MvPolynomial

structure FramesImpl (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  valueNeZero_18 : ∀ β, P.matrixDet (u β) ≠ 0

attribute [instance] FramesImpl.fintype

def evalIff (P : Pair) {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def AevalElimCondition_2 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def CharZeroAlgebraicIndependent_2 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), AevalElimCondition_2 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def DominatesImpl {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace FramesImpl
variable {P : Pair} (𝒰 : FramesImpl P)

abbrev CardCarrier : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.CardCarrier → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.matrixDet (𝒰.u β))

def LogDiscrCondition (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * evalIff P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    infinitePlaceMult (fun β => z.val (P.matrixDet (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def NumberFieldFinrankCondition_151 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : PointImpl P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * evalIff P z) →
      AevalElimCondition_2 I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.LogDiscrCondition ε ρ z

def IdealMvPolynomialCondition_52 (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ),
    CharZeroAlgebraicIndependent_2 I h s → 𝒰.NumberFieldFinrankCondition_151 𝒟 ε I h
end FramesImpl

def CharZeroIntermediateFieldCondition_13 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def NumberFieldLogHeightCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def NumberFieldInfinitePlaceCondition_2 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), infinitePlaceMult j u a b ≤ ∑ β, logHeight₁ (j β)

def NumberFieldAbsoluteValueCondition_2 : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', infinitePlaceMult j u a b ≤ infinitePlaceMult j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def CharZeroIntermediateFieldCondition_20 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : PointImpl K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def CharZeroIsAlgebraicCondition_4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def AlgebraicIndependentIsAlgebraic : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def CharZeroIntermediateFieldCondition_46 : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → DominatesImpl I e →
    ∃ (X : FieldCharZeroCharZeroContractionData) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def PairFramesCondition_2 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : FramesImpl P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : FieldCharZeroCharZeroContractionData) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : PointImpl P.K F) (z : PointImpl X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * evalIff P z₀) → 𝒰.LogDiscrCondition ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * evalIff P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def PairFramesCondition (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : FramesImpl P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.IdealMvPolynomialCondition_52 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.CardCarrier) ℤ), I.IsPrime → DominatesImpl I 𝒰.gen → h ∉ I → CharZeroAlgebraicIndependent_2 I h (s + 1) →
      ∃ h' ∉ I, 𝒰.NumberFieldFinrankCondition_151 𝒟 ε I h'

def PairFramesCondition_3 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : FramesImpl P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.IdealMvPolynomialCondition_52 𝒟 ε s

def DualConditionCondition_15 : Prop := DualCondition_2 → CharZeroIntermediateFieldCondition_46

def FramesCondition_7 : Prop := CharZeroIntermediateFieldCondition_13 → NumberFieldLogHeightCondition_5 → NumberFieldAbsoluteValueCondition_2 → CharZeroIntermediateFieldCondition_11 →
  ∀ 𝒟, MatrixDetNumberFieldCondition 𝒟 → PairFramesCondition_2 𝒟

def FramesCondition_5 : Prop := CharZeroIntermediateFieldCondition_20 → CharZeroIsAlgebraicCondition_4 → AlgebraicIndependentIsAlgebraic → CharZeroIntermediateFieldCondition_46 →
  ∀ 𝒟, PairFramesCondition_2 𝒟 → PairFramesCondition 𝒟

def FramesCondition_4 : Prop := ∀ 𝒟, PairFramesCondition 𝒟 → PairFramesCondition_3 𝒟

def FramesCondition_6 : Prop := CharZeroIntermediateFieldCondition_13 → NumberFieldLogHeightCondition_5 → NumberFieldInfinitePlaceCondition_2 →
  ∀ 𝒟, PairFramesCondition_3 𝒟 → PairNumberFieldCondition_2 𝒟 fun C L => C * (1 + L)

theorem dualContraction (mvPolynomialDistinct : CharZeroIntermediateFieldCondition_13) (coordinate : NumberFieldLogHeightCondition_5) (le : NumberFieldInfinitePlaceCondition_2)
    (compare : NumberFieldAbsoluteValueCondition_2) (point : CharZeroIntermediateFieldCondition_20) (isAlgebraicAdjoin : CharZeroIsAlgebraicCondition_4)
    (exchange : AlgebraicIndependentIsAlgebraic) (specIdentity : DualConditionCondition_15) (relation : FramesCondition_7)
    (part : FramesCondition_5) (all : FramesCondition_4) (final : FramesCondition_6) : AbcRelativeFixedDegreeCondition :=
  fun dual contraction 𝒟 gate => final mvPolynomialDistinct coordinate le 𝒟 (all 𝒟
    (part point isAlgebraicAdjoin exchange (specIdentity dual) 𝒟 (relation mvPolynomialDistinct coordinate compare contraction 𝒟 gate)))

end Arithmetic.V.CharZeroCondition
