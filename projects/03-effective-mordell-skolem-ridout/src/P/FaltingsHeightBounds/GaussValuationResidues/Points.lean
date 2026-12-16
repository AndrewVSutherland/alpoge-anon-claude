module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ω] {g : ℕ}

abbrev filterInProof_3 (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicClosureCarrier] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def LetIToAlgebraCondition (a : F →ₐ[AlgebraicClosureCarrier] Ω) (b : E →ₐ[AlgebraicClosureCarrier] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent AlgebraicClosureCarrier x → LinearIndependent E (a ∘ x)

def AlgebraMapCondition_9 (s : FieldPointAbsoluteValueStrictData) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap AlgebraicClosureCarrier Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def LetIToAlgebraCondition_2 (b : E →ₐ[AlgebraicClosureCarrier] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ContinuousOnPtsCondition (filterInProof_3 w b) w t

def LeadInlCarrier (s : FieldPointAbsoluteValueStrictData) (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicClosureCarrier] Ω) (b : E →ₐ[AlgebraicClosureCarrier] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → AlgebraicClosureCarrier, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def ArithmeticAbelianHeightsCondition_42 (s : FieldPointAbsoluteValueStrictData) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, ValuationPlaceFrameData s v T

def SubringClosureCondition (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def CharZeroCondition_2 (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (K : Subfield F) (π : AlgebraicClosureCarrier) : Prop :=
  algebraMap AlgebraicClosureCarrier F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def ArithmeticAbelianHeightsCondition_11 (s : FieldPointAbsoluteValueStrictData) (L : Subfield AlgebraicClosureCarrier) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure PointsImpl (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'], (Ω →ₐ[AlgebraicClosureCarrier] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω], (F →ₐ[AlgebraicClosureCarrier] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (a b : F →ₐ[AlgebraicClosureCarrier] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω')
    (a : F →ₐ[AlgebraicClosureCarrier] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (a b : F →ₐ[AlgebraicClosureCarrier] Ω), LetIToAlgebraCondition a b →
    ∃ c, pt c = pt a + pt b ∧ LetIToAlgebraCondition c b
  neg : ∃ ι : F →ₐ[AlgebraicClosureCarrier] F, pt ι = -pt (AlgHom.id AlgebraicClosureCarrier F)

def arithmeticAbelianHeights_29 (a b : F →ₐ[AlgebraicClosureCarrier] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄AlgebraicClosureCarrier] :=
  natDegreeIdentity AlgebraicClosureCarrier (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def PointsImpl.PointsCondition_8 (G : PointsImpl F) (P : ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ] (_ _ _ : F →ₐ[AlgebraicClosureCarrier] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ] (a b c : F →ₐ[AlgebraicClosureCarrier] Φ), IsCompositumAlgebraMapCondition_2 a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def PointsImpl.ContDiffOnCondition (G : PointsImpl F) (φ : F) (x : Fin g → F) : Prop := BijectiveOfRealCondition AlgebraicClosureCarrier x ∧ φ ≠ 0 ∧
  G.PointsCondition_8 fun _ _ _ a b c => arithmeticAbelianHeights_29 c b φ x = arithmeticAbelianHeights_29 a b φ x ∨ arithmeticAbelianHeights_29 c b φ x = -arithmeticAbelianHeights_29 a b φ x

def ArithmeticAbelianHeightsCondition_281 (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ω],
    (F →ₐ[AlgebraicClosureCarrier] Ω) → (E →ₐ[AlgebraicClosureCarrier] Ω) → FieldPointAbsoluteValueStrictData → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ω] a b s w,
    AlgebraMapCondition_9 s w → P F E Ω a b s w

def IsAlgClosedIsSeparableCondition : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def ArithmeticAbelianHeightsCondition_6 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E],
  (∀ (g : ℕ) (T : Fin g → F), BijectiveOfRealCondition AlgebraicClosureCarrier T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicClosureCarrier Φ) (i₁ : F →ₐ[AlgebraicClosureCarrier] Φ)
    (i₂ : E →ₐ[AlgebraicClosureCarrier] Φ), IsCompositumAlgebraMapCondition_2 i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (a : F →ₐ[AlgebraicClosureCarrier] Ω)
  (b : E →ₐ[AlgebraicClosureCarrier] Ω), (LetIToAlgebraCondition a b → LetIToAlgebraCondition b a) ∧
    (IsCompositumAlgebraMapCondition_2 a b ↔ LetIToAlgebraCondition a b ∧ adjoin AlgebraicClosureCarrier (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ] (i₁ : F →ₐ[AlgebraicClosureCarrier] Φ) (i₂ : E →ₐ[AlgebraicClosureCarrier] Φ), IsCompositumAlgebraMapCondition_2 i₁ i₂ → LetIToAlgebraCondition a b →
      ∃ l : Φ →ₐ[AlgebraicClosureCarrier] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def ValuationSubringCondition_10 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), IsIntegralAlgebraMapCondition E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def UnivAlgebraMapCondition : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => (ArithmeticCondition_4 s v → AlgebraMapCondition_9 s v) ∧ ∀ g, ArithmeticAbelianHeightsCondition_42 s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ SubringClosureCondition v Set.univ (S ∪ algebraMap AlgebraicClosureCarrier F '' {c | s.v c ≤ 1})

def FilterCondition_8 : Prop := ArithmeticAbelianHeightsCondition_281 fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w a) → LetIToAlgebraCondition_2 b w (a ∘ T) → LeadInlCarrier s w a b

def FilterCondition_7 : Prop := ArithmeticAbelianHeightsCondition_281 fun F _ _ _ _ _ _ _ _ a b s w => LeadInlCarrier s w a b → LeadInlCarrier s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), ContinuousOnPtsCondition s.v (filterInProof_3 w a) T → LetIToAlgebraCondition_2 b w (a ∘ T)) ∧
  ∀ g, ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w a) → LetIToAlgebraCondition a b

def FreeRing : Prop := ArithmeticAbelianHeightsCondition_281 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, IsCompositumAlgebraMapCondition_2 a b → ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w a) →
  LeadInlCarrier s w a b → SubringClosureCondition w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (ArithmeticCondition_4 s (filterInProof_3 w b) → ArithmeticCondition_4 s w)

def FilterCondition_9 : Prop := ArithmeticAbelianHeightsCondition_281 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', AlgebraMapCondition_9 s w' → IsCompositumAlgebraMapCondition_2 a b →
  ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w a) → LeadInlCarrier s w a b → LeadInlCarrier s w' a b → filterInProof_3 w' a = filterInProof_3 w a → filterInProof_3 w' b = filterInProof_3 w b → w' = w

def FilterCondition_6 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E]
  [Algebra AlgebraicClosureCarrier Ω] (a : F →ₐ[AlgebraicClosureCarrier] Ω) (b : E →ₐ[AlgebraicClosureCarrier] Ω) s g v u, IsCompositumAlgebraMapCondition_2 a b → ArithmeticAbelianHeightsCondition_42 s g v → AlgebraMapCondition_9 s u →
    ∃ w, AlgebraMapCondition_9 s w ∧ filterInProof_3 w a = v ∧ filterInProof_3 w b = u ∧ LeadInlCarrier s w a b

def FilterAppendCondition : Prop := ArithmeticAbelianHeightsCondition_281 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  IsCompositumAlgebraMapCondition_2 a b → ArithmeticCondition_4 s w → ValuationPlaceFrameData s (filterInProof_3 w a) T → ValuationPlaceFrameData s (filterInProof_3 w b) T' →
    (LeadInlCarrier s w a b ↔ OrthonormalCondition w (Fin.append (a ∘ T) (b ∘ T')))

def FilterCondition_5 : Prop := ArithmeticAbelianHeightsCondition_281 fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ]
  (i₁ i₂ c : F →ₐ[AlgebraicClosureCarrier] Φ) (l : Φ →ₐ[AlgebraicClosureCarrier] Ω) (u : F →ₐ[AlgebraicClosureCarrier] E), IsCompositumAlgebraMapCondition_2 i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w b) → ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w (l.comp c)) → LeadInlCarrier s w b e →
    LeadInlCarrier s (filterInProof_3 w l) c i₁ → LeadInlCarrier s w (l.comp c) e

def ValuationCondition_25 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Φ] (a b c : F →ₐ[AlgebraicClosureCarrier] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), IsCompositumAlgebraMapCondition_2 a b → IsCompositumAlgebraMapCondition_2 c b → BijectiveOfRealCondition AlgebraicClosureCarrier x →
  φ ≠ 0 → arithmeticAbelianHeights_29 c b φ x = arithmeticAbelianHeights_29 a b φ x ∨ arithmeticAbelianHeights_29 c b φ x = -arithmeticAbelianHeights_29 a b φ x → ArithmeticCondition_4 s w → LeadInlCarrier s w a b →
  ArithmeticConditionCondition s (filterInProof_3 w a) (natDegreeIdentity AlgebraicClosureCarrier φ x) t₁ → ArithmeticConditionCondition s (filterInProof_3 w b) (natDegreeIdentity AlgebraicClosureCarrier φ x) t₂ →
    ∃ t₃, ArithmeticConditionCondition s (filterInProof_3 w c) (natDegreeIdentity AlgebraicClosureCarrier φ x) t₃ ∧ t₁ ≤ t₃ ∧ (LeadInlCarrier s w c b ↔ t₃ = t₁)

def SubfieldAlgebraMapCondition_2 : Prop := ArithmeticAbelianHeightsCondition_281 fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield AlgebraicClosureCarrier) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : AlgebraicClosureCarrier), LeadInlCarrier s w a b → ArithmeticAbelianHeightsCondition_11 s L → π ∈ L → (∀ c ∈ L, algebraMap AlgebraicClosureCarrier F c ∈ K₁) →
  (∀ c ∈ L, algebraMap AlgebraicClosureCarrier E c ∈ K₂) → CharZeroCondition_2 s (filterInProof_3 w a) K₁ π → CharZeroCondition_2 s (filterInProof_3 w b) K₂ π₂ →
    CharZeroCondition_2 s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ SubringClosureCondition w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def RingAutAlgebraicNumbersCondition : Prop := ∀ s : FieldPointAbsoluteValueStrictData, ∃ L : Subfield AlgebraicClosureCarrier, ArithmeticAbelianHeightsCondition_11 s L ∧ ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) → CharZeroCondition_2 s v K π →
    CharZeroCondition_2 s v (Subfield.closure (K ∪ algebraMap AlgebraicClosureCarrier F '' L)) π

def SubfieldClosureCondition_2 : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset AlgebraicClosureCarrier), ArithmeticCondition_4 s v →
  ArithmeticCondition_4 s v' → ∃ (L : Subfield AlgebraicClosureCarrier) (π : AlgebraicClosureCarrier), ArithmeticAbelianHeightsCondition_11 s L ∧ π ∈ L ∧ (C : Set AlgebraicClosureCarrier) ⊆ L ∧
    CharZeroCondition_2 s v (Subfield.closure (S ∪ algebraMap AlgebraicClosureCarrier F '' L)) π ∧
    CharZeroCondition_2 s v' (Subfield.closure (S ∪ algebraMap AlgebraicClosureCarrier F '' L)) π

def SubfieldAlgebraMapCondition : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield AlgebraicClosureCarrier)
  (K : Subfield F) (π : AlgebraicClosureCarrier) (t : ℝ≥0), ArithmeticAbelianHeightsCondition_11 s L → π ∈ L → (∀ c ∈ L, algebraMap AlgebraicClosureCarrier F c ∈ K) → CharZeroCondition_2 s v K π →
  adjoin AlgebraicClosureCarrier (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → BijectiveOfRealCondition AlgebraicClosureCarrier x → φ ≠ 0 → ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def ArithmeticAbelianHeightsCondition_39 (P : ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F], PointsImpl F → FieldPointAbsoluteValueStrictData → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] G s g, P F G s g

def ArithmeticAbelianHeightsCondition_23 : Prop := ArithmeticAbelianHeightsCondition_39 fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ψ] (c : F →ₐ[AlgebraicClosureCarrier] Ψ) (e : E →ₐ[AlgebraicClosureCarrier] Ψ) (a : F →ₐ[AlgebraicClosureCarrier] E), BijectiveOfRealCondition AlgebraicClosureCarrier T →
  IsCompositumAlgebraMapCondition_2 c e → ∃ τ : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ, (∀ y, τ (e y) = e y) ∧ IsCompositumAlgebraMapCondition_2 ((τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def ValuationCondition_28 : Prop := ArithmeticAbelianHeightsCondition_39 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.ContDiffOnCondition φ x →
  valuationInProof_3 s φ x < ⊤ → ArithmeticAbelianHeightsCondition_42 s g v → ArithmeticAbelianHeightsCondition_42 s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, ArithmeticConditionCondition s y (natDegreeIdentity AlgebraicClosureCarrier φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.PointsCondition_8 fun _ _ _ a b c => ∀ w, ArithmeticCondition_4 s w → LeadInlCarrier s w a b → filterInProof_3 w a ∈ 𝒞 → filterInProof_3 w b ∈ 𝒞 → filterInProof_3 w c ∈ 𝒞

def IsAlgClosedValuationCondition : Prop := ArithmeticAbelianHeightsCondition_48 fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), ArithmeticAbelianHeightsCondition_42 s g v →
  AlgebraMapCondition_9 s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap AlgebraicClosureCarrier F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap AlgebraicClosureCarrier Ω c, h'⟩) →
    ∃ a : F →ₐ[AlgebraicClosureCarrier] Ω, filterInProof_3 w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def ValuationFilterCondition_2 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Φ] (a b c : F →ₐ[AlgebraicClosureCarrier] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), IsCompositumAlgebraMapCondition_2 a b → AlgebraMapCondition_9 s w → LeadInlCarrier s w a b → ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w a) →
  ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w c) → ¬LeadInlCarrier s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[AlgebraicClosureCarrier] Ω), AlgebraMapCondition_9 s w₀ ∧ filterInProof_3 w₀ l = w ∧ filterInProof_3 w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, LetIToAlgebraCondition_2 (l.comp a) w₀ ![l' (a f)]

def ArithmeticAbelianHeightsCondition_15 : Prop := ArithmeticAbelianHeightsCondition_48 fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) (ρ δ : ℝ≥0), AlgebraMapCondition_9 s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def PointsImpl.ValuationFilterCondition_3 (G : PointsImpl F) (s : FieldPointAbsoluteValueStrictData) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra AlgebraicClosureCarrier Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[AlgebraicClosureCarrier] Ψ) (e : Ω →ₐ[AlgebraicClosureCarrier] Ψ)
    (τ : Ψ ≃ₐ[AlgebraicClosureCarrier] Ψ) (ρ : ℝ≥0), AlgebraMapCondition_9 s W ∧ filterInProof_3 W e = w₀ ∧ LeadInlCarrier s W c e ∧ ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[AlgebraicClosureCarrier] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def ValuationFilterCondition : Prop := ArithmeticAbelianHeightsCondition_39 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[AlgebraicClosureCarrier] Ω) (x : Valuation F ℝ≥0), AlgebraMapCondition_9 s w₀ → filterInProof_3 w₀ u' = filterInProof_3 w₀ u → ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w₀ u) →
  ArithmeticAbelianHeightsCondition_42 s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.PointsCondition_8 fun _ _ _ a b c => ∀ w, ArithmeticCondition_4 s w →
    LeadInlCarrier s w a b → filterInProof_3 w a = filterInProof_3 w₀ u → filterInProof_3 w b = x → LeadInlCarrier s w c a ∧ ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w c)) →
      G.ValuationFilterCondition_3 s g w₀ (G.pt u' - G.pt u)

def CoeffFrameCondition : Prop := ArithmeticAbelianHeightsCondition_39 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[AlgebraicClosureCarrier] Ω) (ν : F →ₐ[AlgebraicClosureCarrier] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id AlgebraicClosureCarrier F) → filterInProof_3 η ν = η → ArithmeticAbelianHeightsCondition_42 s g η → filterInProof_3 w₀ a = η → filterInProof_3 w₀ a' = η →
    G.ValuationFilterCondition_3 s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬LetIToAlgebraCondition_2 a w₀ ![a' f]

def AlgHomFilterCondition : Prop := ArithmeticAbelianHeightsCondition_39 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[AlgebraicClosureCarrier] F) (m : ℕ) η (t : ℝ≥0),
  G.ContDiffOnCondition φ x → valuationInProof_3 s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id AlgebraicClosureCarrier F) → filterInProof_3 η ν = η →
    ArithmeticConditionCondition s η (natDegreeIdentity AlgebraicClosureCarrier φ x) t → valuationInProof_3 s φ x ≤ t

def FiniteDimensionalValuationCondition : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end Arithmetic.AbelianHeights.SmoothPlaces
