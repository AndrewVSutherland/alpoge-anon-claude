module
public import P.FaltingsHeightBounds.NeronModels.ValuationKaehlerDifferential

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module NumberField IsDedekindDomain Neron
open scoped NNReal ENNReal nonZeroDivisors

def topFormModelCoeff {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : TopFormModel L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.eNNReal σ

section
variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ}

def RelIndexCondition (φ : F) (x : Fin g → F) : Prop :=
  BijectiveOfRealCondition AlgebraicClosureCarrier x ∧ φ ≠ 0 ∧ ∀ σ : AlgebraicClosureCarrier →+* ℂ, 0 < topFormModelCoeff σ φ x ∧ topFormModelCoeff σ φ x < ⊤

def ValuationSubringRegularOnCondition (φ : F) (x : Fin g → F) : Prop := ∃ (c : AlgebraicClosureCarrier) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, RegularOn AlgebraicClosureCarrier (S : Set F) (natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier F c * φ) x)
end

def IsCompositumAlgebraMapCondition {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F] (a : L →+* AlgebraicClosureCarrier)
    (ψ : K →+* F) : Prop := IsCompositum a (algebraMap L K) (algebraMap AlgebraicClosureCarrier F) ψ

def FieldPointAbsoluteValueStrictData.HermiteCondition (s : FieldPointAbsoluteValueStrictData) {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicClosureCarrier) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure AddSubgroupAddGtFaithfulRelIndexData (E H : Type) [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] where
  t : H → E ≃ₐ[AlgebraicClosureCarrier] E
  H₀ : AddSubgroup H
  r : H → E
  addGt_5 : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  valueNeZero_51 : ∀ m, r m ≠ 0
  hAddEqMul_3 : ∀ m m', ∃ c : AlgebraicClosureCarrier, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap AlgebraicClosureCarrier E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace AddSubgroupAddGtFaithfulRelIndexData
variable {E H : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] (Θ : AddSubgroupAddGtFaithfulRelIndexData E H)

def RelIndexCondition_6 (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def RangeCondition_5 (G : AddSubgroup H) {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] (j : F →ₐ[AlgebraicClosureCarrier] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def MeasureMassUnivIntegrableData {Φ : Type} [Field Φ] [Algebra AlgebraicClosureCarrier Φ] (i₁ i₂ μ : E →ₐ[AlgebraicClosureCarrier] Φ) : Prop :=
  IsCompositumAlgebraMapCondition_2 i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[AlgebraicClosureCarrier] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def RelIndexCondition_7 : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicClosureCarrier Φ) (i₁ i₂ μ : E →ₐ[AlgebraicClosureCarrier] Φ), Θ.MeasureMassUnivIntegrableData i₁ i₂ μ
end AddSubgroupAddGtFaithfulRelIndexData

def RelIndexCondition_8 (P : ∀ (E H : Type) [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H], AddSubgroupAddGtFaithfulRelIndexData E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] [Finite H] (Θ : AddSubgroupAddGtFaithfulRelIndexData E H), P E H Θ

def NumberFieldCondition_15 (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F],
    (L →+* AlgebraicClosureCarrier) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra AlgebraicClosureCarrier F] (a : L →+* AlgebraicClosureCarrier) (ψ : K →+* F), IsCompositumAlgebraMapCondition a ψ → P L K F a ψ

def IntermediateFieldAdjoinCondition_15 (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)] (F : Type)
    [Field F] [Algebra AlgebraicClosureCarrier F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)] (F : Type) [Field F]
    [Algebra AlgebraicClosureCarrier F] (i : ∀ j, E j →ₐ[AlgebraicClosureCarrier] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    LinearIndependentAdjoinCondition i → IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, Set.range (i j)) = ⊤ → (∀ j, BijectiveOfRealCondition AlgebraicClosureCarrier (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def EventuallyAlgebraMapCondition {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : TopFormModel L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  Eventually L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K'), Q L' j w' c

def CardRelIndexCondition : Prop := RelIndexCondition_8 fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.RelIndexCondition_6 G G') ∧ Θ.RelIndexCondition_6 Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.RelIndexCondition_6 G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' hScIdentity : AddSubgroup H) (l : ℕ), Θ.RelIndexCondition_6 G₀ G₀' → Θ.RelIndexCondition_6 G₁ hScIdentity → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → hScIdentity ≤ G₀' ∧ hScIdentity.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : AlgebraicClosureCarrier, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def IntermediateFieldRangeCondition : Prop := RelIndexCondition_8 fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField AlgebraicClosureCarrier E, Θ.RangeCondition_5 G F.val) ∧ ArithmeticAbelianHeightsCondition_35 fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[AlgebraicClosureCarrier] E) (j' : F' →ₐ[AlgebraicClosureCarrier] E), G ≤ G' → Θ.RangeCondition_5 G j → Θ.RangeCondition_5 G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def RelIndexCondition_5 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra AlgebraicClosureCarrier F₁] [Algebra AlgebraicClosureCarrier F₂]
  [Algebra AlgebraicClosureCarrier F] (i₁ : F₁ →ₐ[AlgebraicClosureCarrier] F) (i₂ : F₂ →ₐ[AlgebraicClosureCarrier] F), IsCompositumAlgebraMapCondition_2 i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[AlgebraicClosureCarrier] F₁) (σ₂ : F₂ ≃ₐ[AlgebraicClosureCarrier] F₂),
      ∃! τ : F ≃ₐ[AlgebraicClosureCarrier] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def AddSubgroupIntermediateField_2 : Prop := RelIndexCondition_8 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ]
  (i₁ i₂ : E →ₐ[AlgebraicClosureCarrier] Φ) (G G' : AddSubgroup H) (y : Φ), IsCompositumAlgebraMapCondition_2 i₁ i₂ → (∀ (τ : Φ ≃ₐ[AlgebraicClosureCarrier] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def AddSubgroupCondition_5 : Prop := RelIndexCondition_8 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ]
  (i₁ i₂ μ : E →ₐ[AlgebraicClosureCarrier] Φ) (G G' : AddSubgroup H), Θ.MeasureMassUnivIntegrableData i₁ i₂ μ → Θ.RelIndexCondition_6 G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[AlgebraicClosureCarrier] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def AddSubgroupCondition_4 : Prop := RelIndexCondition_8 fun E H _ _ _ Θ => Θ.RelIndexCondition_7 → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra AlgebraicClosureCarrier F₁] [Algebra AlgebraicClosureCarrier F₂] (j₁ : F₁ →ₐ[AlgebraicClosureCarrier] E) (j₂ : F₂ →ₐ[AlgebraicClosureCarrier] E) (G₀ G₁ G₀' hScIdentity : AddSubgroup H)
  (a b : H) (ζ : AlgebraicClosureCarrier) (σ₁ : F₁ ≃ₐ[AlgebraicClosureCarrier] F₁) (σ₂ : F₂ ≃ₐ[AlgebraicClosureCarrier] F₂), Θ.RelIndexCondition_6 G₀ G₀' → Θ.RelIndexCondition_6 G₁ hScIdentity → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.RangeCondition_5 G₀ j₁ → Θ.RangeCondition_5 hScIdentity j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F) (i₁ : F₁ →ₐ[AlgebraicClosureCarrier] F) (i₂ : F₂ →ₐ[AlgebraicClosureCarrier] F) (σ τ : F ≃ₐ[AlgebraicClosureCarrier] F)
      (y : F), IsCompositumAlgebraMapCondition_2 i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap AlgebraicClosureCarrier F ζ * (σ y * τ y)

def AddSubgroupRangeConditionCondition : Prop := RelIndexCondition_8 fun E H _ _ _ Θ => Θ.RelIndexCondition_7 → ArithmeticAbelianHeightsCondition_35 fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[AlgebraicClosureCarrier] E) (j' : F' →ₐ[AlgebraicClosureCarrier] E) (s : FieldPointAbsoluteValueStrictData) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.RelIndexCondition_6 G G' → Θ.RangeCondition_5 G j → Θ.RangeCondition_5 G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * valuationInProof_3 s φ x ≤ valuationInProof_3 s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def TopFormModelCoordCondition : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : TopFormModel L F g, BijectiveOfRealCondition L (fun j => (m.coord j : F)) ∧
    ∀ σ, topFormModelCoeff σ (m.coeff : F) (fun j => (m.coord j : F)) = m.eNNReal σ) ∧
  ∀ (φ : F) (x : Fin g → F), BijectiveOfRealCondition L x → φ ≠ 0 →
    (∃ m : TopFormModel L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → topFormModelCoeff σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * topFormModelCoeff σ φ x

def FiniteDimensionalAlgebraMapCondition : Prop := ArithmeticAbelianHeightsCondition_35 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → BijectiveOfRealCondition AlgebraicClosureCarrier x → φ ≠ 0 → BijectiveOfRealCondition AlgebraicClosureCarrier (algebraMap E F ∘ x) ∧ ∀ σ : AlgebraicClosureCarrier →+* ℂ,
    topFormModelCoeff σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * topFormModelCoeff σ φ x

def RelIndexCondition_4 : Prop := IntermediateFieldAdjoinCondition_15 fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => BijectiveOfRealCondition AlgebraicClosureCarrier y

def RelIndexCondition_3 : Prop := IntermediateFieldAdjoinCondition_15 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : AlgebraicClosureCarrier →+* ℂ,
  (∀ j, topFormModelCoeff σ (φ j) (x j) < ⊤) → topFormModelCoeff σ ψ y = ∏ j, topFormModelCoeff σ (φ j) (x j)

def RelIndexCondition_2 : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (BijectiveOfRealCondition L x ↔ BijectiveOfRealCondition AlgebraicClosureCarrier (ψ ∘ x)) ∧ (BijectiveOfRealCondition L x → φ ≠ 0 → ∀ σ : AlgebraicClosureCarrier →+* ℂ,
    topFormModelCoeff σ (ψ φ) (ψ ∘ x) = topFormModelCoeff (σ.comp a) φ x)

def ContinuousSurjectiveCondition : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] (i : E →ₐ[AlgebraicClosureCarrier] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : AlgebraicClosureCarrier), ValuationSubringRegularOnCondition φ x →
    natDegreeIdentity AlgebraicClosureCarrier φ' x' = natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier F c * i φ) (i ∘ x) → ValuationSubringRegularOnCondition φ' x') ∧
  IntermediateFieldAdjoinCondition_15 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, ValuationSubringRegularOnCondition (φ j) (x j)) → ValuationSubringRegularOnCondition ψ y

def NumberFieldCondition_8 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* AlgebraicClosureCarrier),
  (∀ w, ∃ s : FieldPointAbsoluteValueStrictData, s.HermiteCondition a w) ∧ (∀ s : FieldPointAbsoluteValueStrictData, ∃ w, s.HermiteCondition a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : AlgebraicClosureCarrier →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* AlgebraicClosureCarrier, a'.comp b = a

def IntermediateFieldFiniteDimensional_4 : Prop := NumberFieldCondition_15 fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset AlgebraicClosureCarrier), ∃ L₁ : IntermediateField ℚ AlgebraicClosureCarrier, FiniteDimensional ℚ L₁ ∧ (C : Set AlgebraicClosureCarrier) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicClosureCarrier F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* AlgebraicClosureCarrier), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, IsCompositumAlgebraMapCondition a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicClosureCarrier F '' Set.range a')

def SubalgebraValuationCondition_2 : Prop := NumberFieldCondition_15 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FieldPointAbsoluteValueStrictData) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.HermiteCondition a w → CommGroupTopologicalSpaceOpenData w O T → BijectiveOfRealCondition L T →
    ∃ v : Valuation F ℝ≥0, ArithmeticCondition_4 s v ∧ OrthonormalCondition v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def ValuationNumberFieldCondition : Prop := NumberFieldCondition_15 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), ValuationPlaceFrameData s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* AlgebraicClosureCarrier) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ IsCompositumAlgebraMapCondition a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.HermiteCondition a' w' ∧ CommGroupTopologicalSpaceOpenData w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def FractionalIdealSmoothMultipliers : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), BijectiveOfRealCondition L x → I ≠ 0 → (I : Set L) = smoothMultipliers L (𝓞 L) (natDegreeIdentity L φ x) →
    ∀ s : FieldPointAbsoluteValueStrictData, ∃ c ∈ I, 1 ≤ s.v (a c) * valuationInProof_3 s (ψ φ) (ψ ∘ x)

def TopFormModelHeightOneSpectrum : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : TopFormModel L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), EventuallyAlgebraMapCondition m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@IsAbovePlace L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def TopFormModelCoeffCondition_3 : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : TopFormModel L K g) (s : FieldPointAbsoluteValueStrictData) w
  (n : ℕ) (d : L), s.HermiteCondition a w → 1 < s.v (a d) * valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    EventuallyAlgebraMapCondition m fun L' _ _ j w' c =>
      @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def NumberFieldTopFormModelCondition_11 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : TopFormModel L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → EventuallySmoothMultipliersCondition m →
  (EventuallyAlgebraMapCondition m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    EventuallyDegreeBelowCondition m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.eNNReal σ).toReal / 2) / finrank ℚ L)

def TopFormModelFractionalIdealCondition : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : TopFormModel L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → EventuallySmoothMultipliersCondition m →
  (∀ s : FieldPointAbsoluteValueStrictData, ∃ d ∈ J, 1 ≤ s.v (a d) * valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    EventuallyDegreeBelowCondition m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.eNNReal σ).toReal / 2) / finrank ℚ L + 1)

def DepMatrixCondition : Prop := NumberFieldCondition_15 fun K E _ _ _ _ _ _ _ a ψ => NumberFieldCondition_15 fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : TopFormModel K E g) (m' : TopFormModel L E' g') (c : AlgebraicClosureCarrier) (H : ℝ), 0 < r → c ≠ 0 → m.Regular →
    m'.Regular → EventuallySmoothMultipliersCondition m → (∀ s : FieldPointAbsoluteValueStrictData, s.v c * valuationInProof_3 s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : AlgebraicClosureCarrier →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.eNNReal (σ.comp b) ≤ m.eNNReal (σ.comp a) ^ r) →
      EventuallyDegreeBelowCondition m' H → EventuallyDegreeBelowCondition m (H / r + 1)

def TopFormModelCoeffCondition_2 : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : TopFormModel L K g),
  ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) → EventuallySmoothMultipliersCondition m

end Arithmetic.AbelianHeights.Dual
