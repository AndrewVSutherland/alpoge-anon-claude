module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.TopFormModelCoeffCondition
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.IntermediateFieldAlgebraicClosure
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height Neron Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def mapsToIdentity (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def BijectiveCondition (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = mapsToIdentity τ fun j => M * n j

def conjIdentity (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def DetIdentityCondition (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = mapsToIdentity τ q ∧ ∀ l, mapsToIdentity τ l ∈ Λ → ∃ n : ℤ, conjIdentity l q = n

abbrev GenElimCondition (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def IdealSpanCondition (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (GenElimCondition g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = mapsToIdentity τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra AlgebraicClosureCarrier ℂ]

def SiegelAlgebraMapCondition (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := SiegelImpl τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, ArithmeticAbelianHeightsCondition (algebraMap AlgebraicClosureCarrier ℂ) (expInProof_2 M τ (mapsToIdentity τ q)) y

def MatrixAlgCondition (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (expInProof_2 M τ z c)) = κ • expInProof_2 M τ w

variable {E : Type} [Field E] [Algebra AlgebraicClosureCarrier E]

def IntermediateFieldAdjoinCondition_16 (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : CharZeroDerivationRankGermData g M → E) : Prop :=
  IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x) = ⊤ ∧ x (arithmeticAbelianHeights_5 hM) = 1 ∧
    ∀ (P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M)

def ExpCondition_5 (τ : Matrix (Fin g) (Fin g) ℂ) (x : CharZeroDerivationRankGermData g M → E) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ) : Prop :=
  ArithmeticAbelianHeightsCondition (ev : E →+* ℂ) (expInProof_2 M τ z) x

structure MatrixValueZModIntCastData (τ : Matrix (Fin g) (Fin g) ℂ) (x : CharZeroDerivationRankGermData g M → E) (Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, ExpCondition_5 τ x z ev →
    ExpCondition_5 τ x (z + mapsToIdentity τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : IdealSpanCondition τ M (BijectiveCondition τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, conjIdentity (fun j => l j) (fun j => n j / M) = k

structure AbelianVarietyMatrixPointsIntCast {K : Type} [Field K] (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.points ((algebraMap AlgebraicClosureCarrier ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → BijectiveCondition τ 1 z
  high : ∀ z, BijectiveCondition τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  atTopAlgebraMap : ∀ (σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ) h z, ∃ w, A.pointsInProof (σ : ℂ →+* ℂ) h (u z) = u w ∧ MatrixAlgCondition τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def BijectiveConditionCondition (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, BijectiveCondition W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ DetIdentityCondition τ Λ (z (true, j))

omit [Algebra AlgebraicClosureCarrier ℂ]

def GroundNumberFieldCondition_3 (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g R → L), ArithmeticAbelianHeightsCondition i (expInProof R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def MatrixEvenCondition_2 (P : ∀ [Algebra AlgebraicClosureCarrier ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra AlgebraicClosureCarrier ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → SiegelAlgebraMapCondition τ → P g M hM τ

def ArithmeticAbelianHeightsCondition_143 (P : ∀ [Algebra AlgebraicClosureCarrier ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra AlgebraicClosureCarrier E], (CharZeroDerivationRankGermData g M → E) → Prop) : Prop := MatrixEvenCondition_2 fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra AlgebraicClosureCarrier E] (x : CharZeroDerivationRankGermData g M → E), IntermediateFieldAdjoinCondition_16 τ hM x → P g M hM τ E x

def CountableRangeCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (E : Type) [Field E] [Algebra AlgebraicClosureCarrier E] [Countable E]
  (i : E →ₐ[AlgebraicClosureCarrier] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[AlgebraicClosureCarrier] ℂ, ∃ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, ∀ y, σ (i y) = i' y

def BijectiveConditionDenseRange : Prop := MatrixEvenCondition_2 fun _ M _ τ => (∀ z, expInProof_2 M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, expInProof_2 M τ z = κ • expInProof_2 M τ w) ↔ BijectiveCondition τ M (z - w)) ∧
  (∀ σ z, ∃ w, MatrixAlgCondition τ M σ z w) ∧ DenseRange (mapsToIdentity τ) ∧ Function.Injective (mapsToIdentity τ) ∧
  ∀ c, Differentiable ℂ (fun z => expInProof_2 M τ z c) ∧ ∃ z, expInProof_2 M τ z c ≠ 0

def MatrixEvenCondition : Prop := MatrixEvenCondition_2 fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → SiegelAlgebraMapCondition τ' →
  (∀ z, (∀ j, BijectiveCondition τ M (z j)) → BijectiveCondition τ' M' (T z)) →
    ∀ σ z w, (∀ j, MatrixAlgCondition τ M σ (z j) (w j)) → MatrixAlgCondition τ' M' σ (T z) (T w)

def ArithmeticAbelianHeightsCondition_41 : Prop := MatrixEvenCondition_2 fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra AlgebraicClosureCarrier E) (x : CharZeroDerivationRankGermData g M → E), IntermediateFieldAdjoinCondition_16 τ hM x

def FilterCondition : Prop := ArithmeticAbelianHeightsCondition_143 fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[AlgebraicClosureCarrier] ℂ, (∀ j, ExpCondition_5 τ x (z j) (ev j)) ∧
    LinearIndependentAdjoinCondition (E := fun _ => E) ev

def DerivationValuationCondition : Prop := ArithmeticAbelianHeightsCondition_143 fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
  (∀ evalEqZero_5, ExpCondition_5 τ x z evalEqZero_5 → evalEqZero_5 = ev) ∧
  (∀ σ w, MatrixAlgCondition τ M σ z w ↔ ExpCondition_5 τ x w ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp ev)) ∧
  (∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, MatrixAlgCondition τ M σ z z → σ a = a

def ExpConditionCondition_5 : Prop := ArithmeticAbelianHeightsCondition_143 fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[AlgebraicClosureCarrier] E,
  ∀ z ev, ExpCondition_5 τ x z ev → ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t : E →ₐ[AlgebraicClosureCarrier] E))

def haveINeZero_5 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : CharZeroDerivationRankGermData g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def MatrixSiegelCondition_74 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelImpl τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, expInProof_2 M τ (z + mapsToIdentity τ fun j => n' j / M) (haveINeZero_5 hM n) *
      expInProof_2 M τ z (haveINeZero_5 hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        expInProof_2 M τ z (haveINeZero_5 hM (n + n')) *
          expInProof_2 M τ (z + mapsToIdentity τ fun j => n' j / M) (arithmeticAbelianHeights_5 hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = conjIdentity (fun j => n j / M) (fun j => l j) + k

def ArithmeticAbelianHeightsCondition_44 : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x =>
  ∃ Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M), MatrixValueZModIntCastData τ x Θ

def ArithmeticAbelianHeightsCondition_51 : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x =>
  ∀ Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M), MatrixValueZModIntCastData τ x Θ → Θ.RelIndexCondition_7

def SurjectiveNsmulAddMonoidHomCondition : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x =>
  ∀ Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M), MatrixValueZModIntCastData τ x Θ → ∃ ν : E →ₐ[AlgebraicClosureCarrier] E, ∀ a y, Θ.t a (ν y) = ν y

def ExpConditionCondition_3 : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x => ∀ (Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M)) Λ G z
  (ev : E →ₐ[AlgebraicClosureCarrier] ℂ) (σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ) w, MatrixValueZModIntCastData τ x Θ → IdealSpanCondition τ M Λ G → ExpCondition_5 τ x z ev →
    MatrixAlgCondition τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def AddSubgroupBijectiveCondition : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x => ∀ (Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M))
  (Λ : AddSubgroup (Fin g → ℂ)), MatrixValueZModIntCastData τ x Θ → (∀ z ∈ Λ, BijectiveCondition τ 1 z) → (∀ z, BijectiveCondition τ M z → z ∈ Λ) →
    ∃ G G', Θ.RelIndexCondition_6 G G' ∧ IdealSpanCondition τ M (· ∈ Λ) G ∧ IdealSpanCondition τ M (DetIdentityCondition τ Λ) G'

def NumberFieldAbelianVarietyCondition_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.functionField ∧ ∀ P : A.points i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.functionField →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.pointsInProof σ h P = P ↔ σ.comp ψ = ψ

def CharZeroIsIntegralCondition : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra AlgebraicClosureCarrier F] (a : L →+* AlgebraicClosureCarrier) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap AlgebraicClosureCarrier F).comp a → IntermediateField.adjoin AlgebraicClosureCarrier (Set.range ψ) = ⊤ → IsCompositumAlgebraMapCondition a ψ

def NumberFieldAbelianVarietyCondition_8 : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x => ∀ (Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M)) (K : Type)
  [Field K] [NumberField K] (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier) (m : ℕ) u G (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F]
  (j : F →ₐ[AlgebraicClosureCarrier] E), MatrixValueZModIntCastData τ x Θ → AbelianVarietyMatrixPointsIntCast A a τ m u → m ∣ M → IdealSpanCondition τ M (· ∈ u.ker) G →
    Θ.RangeCondition_5 G j → ∃ ψ : A.functionField →+* F, IsCompositumAlgebraMapCondition a ψ

def AddSubgroupIntermediateField : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x => ∀ (Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (GenElimCondition g M)) (F : J → IntermediateField AlgebraicClosureCarrier E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra AlgebraicClosureCarrier Ψ] (x' : CharZeroDerivationRankGermData g' R → Ψ), MatrixValueZModIntCastData τ x Θ → (∀ j, IdealSpanCondition τ M (Λ j) (G j)) →
  (∀ j, Θ.RangeCondition_5 (G j) (F j).val) → Even R → SiegelAlgebraMapCondition W → IntermediateFieldAdjoinCondition_16 W hR x' →
  (∀ z, BijectiveCondition W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[AlgebraicClosureCarrier] Ψ,
    LinearIndependentAdjoinCondition (E := fun j => F j) i ∧ IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, Set.range (i j)) = ⊤

def NumberFieldMvPolynomialCondition_12 : Prop := ArithmeticAbelianHeightsCondition_143 fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* AlgebraicClosureCarrier) (y : CharZeroDerivationRankGermData g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (ψ : intermediateFieldInProof_4 hM ρ →+* E),
    ArithmeticAbelianHeightsCondition ((algebraMap AlgebraicClosureCarrier ℂ).comp a) (expInProof M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    IdealMvPolynomialCondition_10 L ((algebraMap AlgebraicClosureCarrier ℂ).comp a) τ M ∧ RingHomKerCondition L ((algebraMap AlgebraicClosureCarrier ℂ).comp a) τ M F ρ ∧
    IsCompositumAlgebraMapCondition a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (expInProof_10 hM ρ c) = x c

def AlgebraMapCondition_16 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  RelIndexCondition φ₀ x₀ ∧ ValuationSubringRegularOnCondition φ₀ x₀ ∧ ∀ φ x, (RelIndexCondition φ x →
    ∃ c : AlgebraicClosureCarrier, natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier F c * φ₀) x₀) ∧ ∀ c : AlgebraicClosureCarrier, BijectiveOfRealCondition AlgebraicClosureCarrier x → φ ≠ 0 →
      natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier F c * φ₀) x₀ →
        ∀ σ : AlgebraicClosureCarrier →+* ℂ, topFormModelCoeff σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * topFormModelCoeff σ φ₀ x₀

def ArithmeticAbelianHeightsCondition_27 : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ ArithmeticAbelianHeightsCondition_143 fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), AlgebraMapCondition_16 φ₀ x₀

def ArithmeticAbelianHeightsCondition_81 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] (a : E →ₐ[AlgebraicClosureCarrier] F)
  (j : F →ₐ[AlgebraicClosureCarrier] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), AlgebraMapCondition_16 φ₀ x₀ → AlgebraMapCondition_16 (a φ₀) (a ∘ x₀)

def TopFormModelRegularCondition : Prop := NumberFieldCondition_15 fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  AlgebraMapCondition_16 φ₀ x₀ → ∃ m : TopFormModel L K g, m.Regular ∧ ∀ m' : TopFormModel L K g,
    m'.Regular ↔ ∃ a : L, m'.algebraMapCoeff L K = algebraMap L K a • m.algebraMapCoeff L K

def IntermediateFieldNumberField (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ AlgebraicClosureCarrier) [NumberField K] (A : AbelianVariety K),
    ∃ (_ : Algebra AlgebraicClosureCarrier ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      SiegelAlgebraMapCondition τ ∧ SiegelAlgebraMapCondition W ∧ AbelianVarietyMatrixPointsIntCast A (algebraMap K AlgebraicClosureCarrier) τ m u ∧ BijectiveConditionCondition τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) → GroundNumberFieldCondition_3 W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def NumberFieldAbelianVarietyCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  SiegelAlgebraMapCondition τ → SiegelAlgebraMapCondition W → AbelianVarietyMatrixPointsIntCast A a τ m u → BijectiveConditionCondition τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra AlgebraicClosureCarrier F) (_ : Algebra AlgebraicClosureCarrier Ψ) (ψ : A.functionField →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : CharZeroDerivationRankGermData (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : AlgebraicClosureCarrier),
      IsCompositumAlgebraMapCondition a ψ ∧ AlgebraMapCondition_16 φ₀ x₀ ∧ IntermediateFieldAdjoinCondition_16 W hR x' ∧ RelIndexCondition φ₁ x₁ ∧ ValuationSubringRegularOnCondition φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : FieldPointAbsoluteValueStrictData, s.v c * valuationInProof_3 s φ₁ x₁ ≤ valuationInProof_3 s φ₀ x₀ ^ 8) ∧
      ∀ σ : AlgebraicClosureCarrier →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * topFormModelCoeff σ φ₁ x₁ ≤ topFormModelCoeff σ φ₀ x₀ ^ 8

def MatrixDerivationCondition : Prop := ∀ (K : IntermediateField ℚ AlgebraicClosureCarrier) [NumberField K] (A : AbelianVariety K),
  (A.dim = 0 → A.MatrixDimCondition_2 ∧ Function.Surjective (algebraMap K A.functionField)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w

end Arithmetic.AbelianHeights.Dual
