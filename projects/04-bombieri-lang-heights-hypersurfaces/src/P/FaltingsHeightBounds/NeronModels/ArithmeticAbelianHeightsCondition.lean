module
public import P.FaltingsHeightBounds.SmoothModels.SmoothModel
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition2
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module ThetaEmbeddingBounds
open scoped Nat

def IsNeronSubalgebraCondition : Prop := NumberFieldSubmonoidCondition_2 fun L R _ _ _ A 𝒩 => 𝒩.IsNeronInProof → ∀ O : Subalgebra (𝓞 L) A.functionField,
  IsSmoothPlace L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localRing z ⊆ O

def IsProperValuationSubringCondition : Prop := NumberFieldSubmonoidCondition_2 fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.functionField, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.localRing z ⊆ O

def IsLocalRingIsFractionRingCondition (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def SubalgebraFunctionFieldCondition : Prop := NumberFieldSubmonoidCondition_2 fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.functionField,
  IsLocalRingIsFractionRingCondition L O ∧ 𝒩.localRing z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def NumberFieldSubalgebraCondition_6 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → IsLocalRingIsFractionRingCondition L B →
    (∀ O, IsSmoothPlace L O → B ≤ O → RegularOn L O ω) → RegularOn L B ω

def ToLinearMapSmulEqZModAddRightData : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : AbelianVariety L) (𝒩 : SmoothModel A R), 𝒩.IsNeronInProof ∧ IsProper 𝒩.hom

def NumberFieldAbelianVarietyCondition_3 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : AbelianVariety L), ∃ (A' : AbelianVariety L') (ψ : A.functionField →+* A'.functionField),
    IsCompositum a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure CommGroupTopologicalSpaceOpenData (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : IsSmoothPlace L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def NumberFieldIsCompositumCondition_6 (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    IsCompositum (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → IsAbovePlace w w' →
      P L' K' w'

def NumberFieldSubalgebraCondition_2 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), CommGroupTopologicalSpaceOpenData w O T → NumberFieldIsCompositumCondition_6 K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', CommGroupTopologicalSpaceOpenData w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def NumberFieldHeightOneSpectrum_8 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → MvPolynomialAevalCondition_9 w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ CommGroupTopologicalSpaceOpenData w O' T

def ValuationAlgebraMapNatTraceDualData (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬NumberFieldIsCompositumCondition_6 K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        CommGroupTopologicalSpaceOpenData w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def NumberFieldHeightOneSpectrum_114 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, CommGroupTopologicalSpaceOpenData w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def PadicValNatCondition_2 : Prop := ValuationAlgebraMapNatTraceDualData (· < ·) fun _ _ => 1
def PadicValNatCondition_10 : Prop := ValuationAlgebraMapNatTraceDualData (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def EventuallySmoothMultipliersCondition_2 {ι : Type} (m : TopFormModel L K g) (y : ι → L) (a : L) : Prop :=
  Eventually L K fun L' K' _ _ _ _ _ => ∀ c ∈ smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def NumberFieldMvPolynomialCondition_4 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CharZeroDerivationRankGermData g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
  (m m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (arithmeticAbelianHeights_5 hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → NumberFieldIntermediateField_4 hM ρ y m₀ N₁ →
  LKCondition hM ρ δ → m.natDegreeIdentity = algebraMap L (intermediateFieldInProof_4 hM ρ) a • m₀.natDegreeIdentity →
  (∀ x : intermediateFieldInProof_4 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    EventuallySmoothMultipliersCondition_2 m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def EventuallySmoothMultipliersCondition (m : TopFormModel L K g) : Prop :=
  Eventually L K fun L' K' _ _ _ _ _ => ∃ c ∈ smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K'), c ≠ 0

def EventuallyDegreeBelowCondition (m : TopFormModel L K g) (H : ℝ) : Prop :=
  Eventually L K fun L' K' _ _ _ _ _ => DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H

def NumberFieldTopFormModelCondition_2 : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : TopFormModel L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.Regular →
  EventuallySmoothMultipliersCondition m → EventuallySmoothMultipliersCondition_2 m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.eNNReal s).toReal / 2) → EventuallyDegreeBelowCondition m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def NumberFieldTopFormModelCondition : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : TopFormModel K E g) (m' : TopFormModel L E' g),
  IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))) →
    (EventuallySmoothMultipliersCondition m' ↔ EventuallySmoothMultipliersCondition m) ∧ ∀ H, EventuallyDegreeBelowCondition m' H → EventuallyDegreeBelowCondition m H

def ArithmeticAbelianHeightsCondition_209 : Prop := IntermediateFieldAlgebraicClosure_2 (fun _ _ _ => 0) fun _ _ _ _ m _ => EventuallySmoothMultipliersCondition m

def MatrixSiegelCondition_75 (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : CharZeroDerivationRankGermData g M → L), ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    IdealMvPolynomialCondition_10 L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), RingHomKerCondition L i τ M F ρ →
      ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular → EventuallySmoothMultipliersCondition m →
        EventuallyDegreeBelowCondition m (2 * logHeight y / finrank ℚ L + C g M)

def NumberFieldTopFormModelCondition_5 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : TopFormModel L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.Regular →
    EventuallyDegreeBelowCondition m H → m.eReal ≤ ((finrank ℚ L * H : ℝ) : EReal)

def rootAck (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := factorialInProof_49 M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def ProConditionLogConditionCondition : Prop := IsNeronSubalgebraCondition → IsProperValuationSubringCondition → SubalgebraFunctionFieldCondition → NumberFieldSubalgebraCondition_6 → IsNeronIsProperCondition
def ProCondition_2 : Prop := NumberFieldHeightOneSpectrum_9 → NumberFieldHeightOneSpectrum_8 → PadicValNatCondition_2
def LogConditionCondition : Prop := NumberFieldHeightOneSpectrum_8 → NumberFieldHeightOneSpectrum_114
def LogConditionCondition_3 : Prop := CharZeroPrimeCondition → NumberFieldHeightOneSpectrum_114 → PadicValNatCondition_10
def LogConditionCondition_5 : Prop := NumberFieldHeightOneSpectrum_9 → NumberFieldHeightOneSpectrum_10 → NumberFieldTopFormModelCondition_4 → NumberFieldHeightOneSpectrum_8 → NumberFieldSubalgebraCondition_2 →
  PadicValNatCondition_2 → PadicValNatCondition_10 → NumberFieldMvPolynomialCondition_4
def LogCondition_22 : Prop := MatrixSiegelCondition_95 → MatrixSiegelCondition_58 → IntermediateFieldAlgebraicClosure_3 → IntermediateFieldAlgebraicClosure_4 →
  NumberFieldIsCompositumCondition → NumberFieldTopFormModelCondition → ArithmeticAbelianHeightsCondition_209
def LogSqrtCondition : Prop := NumberFieldMvPolynomialCondition_4 → NumberFieldTopFormModelCondition_2 → NumberFieldTopFormModelCondition →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), ArithmeticAbelianHeightsCondition_43 L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_14 g M hM) → MatrixSiegelCondition_75 (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def FactorialConditionRootAckCondition : Prop := NumberFieldTopFormModelCondition → ArithmeticAbelianHeightsCondition_209 → FactorialCondition_4 → IntermediateFieldAlgebraicClosure_4 →
  NumberFieldIsCompositumCondition → LogFactorialCondition → IntermediateFieldAlgebraicClosure_5 →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), ThetaNullHeight.MatrixSiegelCondition_20 M₁ C₁ → (MatrixSiegelCondition_75 M₂ fun g M => C₂ g M) →
    EventuallyFunctionFieldCondition (rootAck M₁ M₂ C₁ C₂)
def ArithmeticAbelianHeightsCondition_200 : Prop := IsNeronIsProperCondition → ∀ C, EventuallyFunctionFieldCondition C → NumberFieldAbelianVarietyCondition_7 C
def ArithmeticAbelianHeightsCondition_12 : Prop := NumberFieldSubalgebraCondition_2 → NumberFieldTopFormModelCondition_3 → NumberFieldTopFormModelCondition_8 → NumberFieldTopFormModelCondition_5

end Arithmetic.AbelianHeights.Neron
