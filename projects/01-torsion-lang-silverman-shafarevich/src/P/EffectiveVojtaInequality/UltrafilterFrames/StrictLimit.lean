module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SpaceAnalyticAtCondition
open Polynomial DerivationCharZeroTheory

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def ValuationStrictCondition (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def StrictDerivationCondition (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ finiteSet_2 : Finset M, (∀ g ∈ finiteSet_2, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finiteSet_2, ValuationStrictCondition O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, ValuationStrictCondition O strict D' g
end Defs

def CharZeroValuationSubringCondition_2 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, ValuationStrictCondition O strict D (f.coeff i / f.coeff j)) → ValuationStrictCondition O strict D x

def ValuationSubringMultisetCondition : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def CharZeroIsAlgClosedCondition_40 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def CharZeroIsAlgClosedCondition_13 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ finiteSet_2 : Finset M, (∀ g ∈ finiteSet_2, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finiteSet_2, ValuationStrictCondition O strict D g) →
    ValuationStrictCondition O strict D x

def CharZeroValuationSubringCondition_38 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, StrictDerivationCondition O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def CharZeroIsAlgClosedCondition_94 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, StrictDerivationCondition O K₀ ⊤

structure FieldPointAbsoluteValueStrictData (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : PointImpl K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] FieldPointAbsoluteValueStrictData.field

def FieldPointAbsoluteValueStrictData.size {K : Type} [Field K] (σ : FieldPointAbsoluteValueStrictData K) (g : K) : ℝ := σ.w (σ.z.val g)

def FieldPointAbsoluteValueStrictData.SignIdentityWittVectorCondition {K : Type} [Field K] (σ : FieldPointAbsoluteValueStrictData K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def UltrafilterValuationSubringCondition : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → FieldPointAbsoluteValueStrictData K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def ArithmeticCondition_45 {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, ArithmeticCondition_24 κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def intermediateFieldInProof_19 {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def CharZeroValuationSubringCondition_7 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → matrixDet_2 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ matrixDet_2 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = matrixDet_2 D (Function.update τ a g) / matrixDet_2 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, ValuationStrictCondition O (O.valuation (τ a) ≠ 1) (D' a) g

def CharZeroIntermediateFieldCondition_49 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → ArithmeticCondition_45 κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldInProof_19 κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : FieldPointAbsoluteValueStrictData K, σ.SignIdentityWittVectorCondition G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (matrixDet_2 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (matrixDet_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def CharZeroIntermediateFieldCondition_38 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → DetIdentityCondition κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, matrixDet_2 D τ ≠ 0 ∧ ∀ a, τ a ∈ intermediateFieldInProof_19 κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : FieldPointAbsoluteValueStrictData K, σ.SignIdentityWittVectorCondition G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (matrixDet_2 D (Function.update τ a u) / matrixDet_2 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (matrixDet_2 D (Function.update τ a u) / matrixDet_2 D τ) < 1)

def CharZeroDerivationCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def ArithmeticCondition_566 : Prop := CharZeroValuationSubringCondition_2 → ValuationSubringMultisetCondition → CharZeroIsAlgClosedCondition_40 → CharZeroIsAlgClosedCondition_13
def ArithmeticCondition_382 : Prop := CharZeroIntermediateFieldCondition_5 → CharZeroValuationSubringCondition_38
def ArithmeticCondition_415 : Prop := CharZeroIsAlgClosedCondition_13 → CharZeroValuationSubringCondition_38 → CharZeroIsAlgClosedCondition_94
def ArithmeticCondition_449 : Prop :=
  CharZeroIntermediateFieldCondition_5 → CharZeroIntermediateFieldCondition_3 → CharZeroDerivationCondition_2 → UltrafilterValuationSubringCondition → CharZeroValuationSubringCondition_7 → CharZeroIsAlgClosedCondition_94 → CharZeroIntermediateFieldCondition_49
def ArithmeticCondition_597 : Prop := CharZeroDerivationCondition_2 → UltrafilterValuationSubringCondition → CharZeroValuationSubringCondition_7 → CharZeroIsAlgClosedCondition_13 → CharZeroIntermediateFieldCondition_38

theorem dualLiftInProof_3 (dual : CharZeroIntermediateFieldCondition_5) (ext : CharZeroIntermediateFieldCondition_3) (simple : CharZeroValuationSubringCondition_2)
    (matrixInProof_15 : ValuationSubringMultisetCondition) (isOpenMemTarget : CharZeroIsAlgClosedCondition_40) (limit : UltrafilterValuationSubringCondition) (lift : CharZeroDerivationCondition_2) (powMemO : CharZeroValuationSubringCondition_7)
    (isAlgebraicAdjoin : ArithmeticCondition_566) (step : ArithmeticCondition_382) (top : ArithmeticCondition_415) (residueNeEval : ArithmeticCondition_449)
    (bound : ArithmeticCondition_597) : CharZeroIntermediateFieldCondition_49 ∧ CharZeroIntermediateFieldCondition_38 :=
  ⟨residueNeEval dual ext lift limit powMemO (top (isAlgebraicAdjoin simple matrixInProof_15 isOpenMemTarget) (step dual)),
    bound lift limit powMemO (isAlgebraicAdjoin simple matrixInProof_15 isOpenMemTarget)⟩

end Arithmetic.V.SpaceAnalyticAtCondition
