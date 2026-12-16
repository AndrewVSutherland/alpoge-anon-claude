import P.AbcPolynomialMethod.VanishingRuleSystems.Point

section

noncomputable section
namespace ExplicitBounds.AbcToolkit
open NumberField Height Module AbcStatement MvPolynomial

structure FramesImpl (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  valueNeZero_18 : ∀ β, P.matrixDet (u β) ≠ 0

attribute [instance] FramesImpl.fintype

def evalTaylor (P : Pair) {F : Type} [Field F] [NumberField F] (z : Arithmetic.V.PointImpl P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace FramesImpl
variable {P : Pair} (𝒰 : FramesImpl P)

abbrev CardCarrier : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def existsIsIntegralFunctionField : 𝒰.CardCarrier → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.matrixDet (𝒰.u β))

end FramesImpl

def NumberFieldLogHeightCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def NumberFieldInfinitePlaceCondition_2 : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      Arithmetic.V.infinitePlaceMult j u a b ≤ ∑ β, logHeight₁ (j β)

def NumberFieldAbsoluteValueCondition_2 : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', Arithmetic.V.infinitePlaceMult j u a b ≤
      Arithmetic.V.infinitePlaceMult j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def DominatesImpl {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end ExplicitBounds.AbcToolkit
