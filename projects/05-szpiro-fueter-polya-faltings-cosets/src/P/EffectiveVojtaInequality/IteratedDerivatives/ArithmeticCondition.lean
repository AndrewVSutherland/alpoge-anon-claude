module
public import P.EffectiveVojtaInequality.IteratedDerivatives.DualConditionCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField Module AbcStatement Filter MvPolynomial

def NumberFieldAlgebraMapCondition : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def DerivationValuationCondition : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumberFieldFieldCharData U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def UltrafilterNumberFieldCondition_4 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumberFieldFieldCharData U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.CharZeroCondition x

def UltrafilterNumberFieldCondition_2 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : PointImpl K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def UltrafilterNumberFieldCondition_5 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.CharZeroCondition y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def CharZeroIntermediateFieldCondition_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def CharZeroIntermediateFieldCondition_6 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → DerivationCharZeroTheory.DetIdentityCondition κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def CharZeroIntermediateFieldCondition_35 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (infinitePlaceInProof : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), infinitePlaceInProof.FG ∧ (⊤ : IntermediateField infinitePlaceInProof K₀).FG ∧ IsTranscendenceBasis infinitePlaceInProof T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ infinitePlaceInProof, j x ∈ κ

def CharZeroInfinitePlaceCondition : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (infinitePlaceInProof : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infinitePlaceInProof T₀ → (∀ x ∈ infinitePlaceInProof, j x ∈ κ) → DerivationCharZeroTheory.DetIdentityCondition infinitePlaceInProof D₀ T₀ →
    DerivationCharZeroTheory.DetIdentityCondition κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def FinitePlacePrimesCondition : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = elimPadicNorm (some (e w)) x

open Classical in
def PrimesLogCondition_11 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', infinitePlaceMult j u a b' = ∑ᶠ w, (Real.log (elimPadicNorm w (j (b w))) -
    w.elim 0 fun q => if ∃ k, elimPadicNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def DualConditionCondition_9 : Prop := NumberFieldAlgebraMapCondition → UltrafilterNumberFieldCondition
def DualConditionCondition_16 : Prop := NumberFieldAlgebraMapCondition → DerivationValuationCondition → UltrafilterNumberFieldCondition_4
def DualConditionCondition_14 : Prop := DerivationValuationCondition → UltrafilterNumberFieldCondition_2
def DualConditionCondition_11 : Prop := DerivationValuationCondition → UltrafilterNumberFieldCondition_5
def DualConditionCondition_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroIntermediateFieldCondition_6 ∧ CharZeroInfinitePlaceCondition
def DualConditionCondition_12 : Prop := DualCondition_2 → UltrafilterNumberFieldCondition_4 → CharZeroIntermediateFieldCondition_50 → CharZeroIntermediateFieldCondition_6 → FieldRangeSubfieldCondition
def ArithmeticCondition_243 : Prop := FinitePlacePrimesCondition → PrimesLogCondition_11
def ArithmeticCondition_580 : Prop :=
  DerivationValuationCondition → UltrafilterNumberFieldCondition_2 → UltrafilterNumberFieldCondition_5 → CharZeroIntermediateFieldCondition_35 → CharZeroInfinitePlaceCondition → PrimesLogCondition_11 → DualConditionCondition_8

theorem ambientHeight (dual : DualCondition_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (height : NumberFieldAlgebraMapCondition) (value : DerivationValuationCondition)
    (generated : CharZeroIntermediateFieldCondition_50) (constants : CharZeroIntermediateFieldCondition_35) (idealNeZero : FinitePlacePrimesCondition) (ambientImpl : DualConditionCondition_9)
    (castNonnegDivNonneg : DualConditionCondition_16) (points : DualConditionCondition_14) (relation : DualConditionCondition_11) (expansionInProof : DualConditionCondition_2)
    (fderivIdentity_2 : DualConditionCondition_12) (sum : ArithmeticCondition_243) (gate : ArithmeticCondition_580) :
    UltrafilterNumberFieldCondition ∧ FieldRangeSubfieldCondition ∧ DualConditionCondition_8 :=
  ⟨ambientImpl height, fderivIdentity_2 dual (castNonnegDivNonneg height value) generated (expansionInProof ext).1,
    gate value (points value) (relation value) constants (expansionInProof ext).2 (sum idealNeZero)⟩

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
