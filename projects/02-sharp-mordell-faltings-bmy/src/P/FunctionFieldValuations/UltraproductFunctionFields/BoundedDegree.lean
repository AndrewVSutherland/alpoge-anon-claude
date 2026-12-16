import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

theorem locInProof_2 : DualDualConditionExpansionData := FamilyHeightBounds.locInProof_2 NodalFamilyLemmas.filterInProof_2 SmoothCurve.submoduleSubfield_10

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev RationalPointInProof (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def FilterLogCondition (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def InlConditionLamCondition (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def CondSuccCondition {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  comapAlgebraMap q ⤳ y ∧ ∀ f ∈ localRing y, ∃ z ∈ U, Value q f z

structure NumberFieldCloseLogHeightSetupData (Φ : WeilFamily) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.LocalRingCondition_2 (comapAlgebraMap q)
  off : comapAlgebraMap q ∉ Set.range Φ.z
  hANeZero : A ≠ 0
  hMap_39 : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → Value q f f' → Value q (u * Φ.s i) a →
    Value q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : WeilFamily} {d : Derivation K L L} (S : NumberFieldCloseLogHeightSetupData Φ d)

abbrev NumberFieldCloseLogHeightSetupData.CardNatAbsCondition (U : ValuationSubring L) (γ : L) : Prop := FilterLogCondition U Φ.k S.A S.B γ

abbrev NumberFieldCloseLogHeightSetupData.Le (S' : NumberFieldCloseLogHeightSetupData Φ' d) (b : Set L) : Prop := SubringMapsCondition.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def NumberFieldCloseLogHeightSetupData.BaseCondition_2 (γ : Φ.X → L) : Prop := ∀ y, comapAlgebraMap S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, comapAlgebraMap S.q ⤳ z → Value S.q (Φ.valuationBound_8 y / Φ.valuationBound_8 z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.SubgroupEquivBoxPminData (Φ.valuationBound_8 y) f e →
    Value S.q f f' → Value S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ localRing y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, Value S.q f z) → S.CardNatAbsCondition U (γ y)

def ArithmeticHeightCondition (Φ : WeilFamily) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), IsImage p Φ.s (σ ∘ a) ∧ IsImage p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def CharZeroDerivationCondition_28 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : WeilFamily} {d : Derivation K L L},
    NumberFieldCloseLogHeightSetupData Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : WeilFamily)
  (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d), P S

def ArithmeticCondition_210 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), SurjectiveCondition 𝒰 e →
    SurjectiveCondition 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def SizePolyCentreClassesData : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → FilterLogCondition U k A B γ → (∀ γ', FilterLogCondition U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → FilterLogCondition U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def HyperbolicUniformPointsCondition : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, AevalUniformBoundsCondition β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def GenusSubmoduleCondition : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ maximalIdealEqLog K L, InlConditionLamCondition O A a →
  InlConditionLamCondition O B b → InlConditionLamCondition O A' a' → InlConditionLamCondition O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, AevalUniformBoundsCondition β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, AevalUniformBoundsCondition β → Le (β N) k k' l a b a' b'

def ValuationSubringTranscendental_2 : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), HermiteCondition W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : OrderEmbOfFinCondition L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, MatrixAlgCondition K V.V x → F ∈ V.V) → F ∈ U

def AlgebraMapCondition_3 : Prop := CharZeroDerivationCondition_28 fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, RationalPointInProof W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, CondSuccCondition S.q U y ∧ Φ.π y ⤳ τ ∧ (HermiteCondition W U → Φ.π y = τ)

def GeneralPositionImpl : Prop := CharZeroDerivationCondition_28 fun S => ∃ γ, S.BaseCondition_2 γ

def NumberFieldFinrankCondition_17 : Prop := CharZeroDerivationCondition_28 fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), RationalPointInProof W →
  HermiteCondition W U → ∃ j > 0, ∃ η γ, S.CardNatAbsCondition U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.CardNatAbsCondition U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def LogImpl : Prop := CharZeroDerivationCondition_28 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, RationalPointInProof U →
  ∃ γ v, S.CardNatAbsCondition U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def NumberFieldAddSubmonoidCondition : Prop := CharZeroDerivationCondition_28 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, RationalPointInProof U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, RationalPointInProof U' → (∀ x ∈ s, x ∈ U') →
    S.CardNatAbsCondition U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def ContainsSpecialLinearNumberField : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (Φ Φ' : WeilFamily) (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (S' : NumberFieldCloseLogHeightSetupData Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, RationalPointInProof U → S.Le S' U

def UltrafilterSurjectiveCondition_3 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), SurjectiveCondition 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def DerivationCondition_14 : Prop := ArithmeticCondition_210 fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def DerivationOpensConditionCondition : Prop := ArithmeticCondition_210 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : WeilFamily)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, NumberFieldCloseLogHeightSetupData Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : NumberFieldCloseLogHeightSetupData Φ δ, OpensCondition_2 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def DegSubSummableDegData : Prop := ∀ (Φ : WeilFamily) (y : Φ.X), Φ.LocalRingCondition_2 y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d), comapAlgebraMap S.q ∈ O →
    ∃ x, Value S.q u x ∧ d x ≠ 0 ∧ (adjoin K (finrankEqLogHeight S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, finrankEqLogHeight S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def CharZeroDerivationCondition_27 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), AlgebraicFunctionFields.V.submoduleInProof_4 K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def PrimeCharPCondition : Prop := CharZeroDerivationCondition_28 fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  finrankEqLogHeight S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : NumberFieldCloseLogHeightSetupData Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def IsAlgClosedIntermediateField_2 : Prop := ArithmeticCondition_210 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, AlgebraicFunctionFields.V.submoduleInProof_4 K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def BoundedDegreeImpl : Prop := ∀ Φ Φ' : WeilFamily, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : NumberFieldCloseLogHeightSetupData Φ d) (S' : NumberFieldCloseLogHeightSetupData Φ' d), adjoin K (finrankEqLogHeight S.q) = ⊤ →
  adjoin K (finrankEqLogHeight S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, AevalUniformBoundsCondition β → S.Le S' (β N)

def ComputableSizedCondition : Prop := ∀ (Φ : WeilFamily) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : SmoothCurve K) (p : C.X ⟶ P.C.X) (x : C.Point),
  Φ.HasHeight Φ.s Φ.r Φ.k m P w → IsPullbackSpecCondition p → p x.valuationLtOne_4 = P.x.valuationLtOne_4 → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ ArithmeticHeightCondition Φ (x.1 ≫ i) w

def CharZeroPointCondition_10 : Prop := ∀ (Φ : WeilFamily) (K : Type) [Field K] [CharZero K] (φ : Φ.ModelValuationSubringFieldAdjoinData K) (x : φ.C.Point)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.valuationLtOne_4 ∉ Set.range Φ.z → ∃ S : NumberFieldCloseLogHeightSetupData Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = localRing z → ∃ κ, ∃ a ∈ O, S.CardNatAbsCondition O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def CharZeroPointCondition_8 : Prop := ∀ (Φ : WeilFamily) (K : Type) [Field K] [CharZero K] (φ : Φ.ModelValuationSubringFieldAdjoinData K) (x : φ.C.Point)
  (d : Derivation K φ.C.field φ.C.field) (S : NumberFieldCloseLogHeightSetupData Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = localRing x.valuationLtOne_4 → IsImage (x.1 ≫ φ.i) Φ.s a → IsImage (x.1 ≫ φ.i) Φ.r b →
    InlConditionLamCondition O S.A a ∧ InlConditionLamCondition O S.B b

def mvPolynomialMatrix : Prop := SmoothCurve.Comparable

structure ValuationData_7 : Prop extends DescendProjectiveData

structure ValuationDataValuationData_5 : Prop extends ValuationData_7 where
  valuationInProof_24 : SubringMapsCondition.SizePolyCentreClassesData

structure ValuationData_8 : Prop extends ValuationDataValuationData_5 where
  valuationInProof_41 : SubringMapsCondition.HyperbolicUniformPointsCondition

structure ValuationDataValuationData_7 : Prop extends ValuationData_8 where
  valuationInProof_40 : SubringMapsCondition.GenusSubmoduleCondition

structure ValuationData_5 : Prop extends ValuationDataValuationData_7 where
  valuationInProof_25 : SubringMapsCondition.ValuationSubringTranscendental_2

structure ValuationDataValuationData : Prop extends ValuationData_5 where
  valuationInProof_36 : SubringMapsCondition.AlgebraMapCondition_3

structure GeneralPositionValuationData : Prop extends ValuationDataValuationData where
  generalPosition_3 : SubringMapsCondition.GeneralPositionImpl

structure ValuationData : Prop extends GeneralPositionValuationData where
  valuationInProof_35 : SubringMapsCondition.NumberFieldFinrankCondition_17

structure LogValuationData : Prop extends ValuationData where
  algebraMapAlgebraicNumbers_4 : SubringMapsCondition.LogImpl

structure ValuationSubringData : Prop extends LogValuationData where
  valuationInProof_19 : SubringMapsCondition.NumberFieldAddSubmonoidCondition

structure ValuationData_2 : Prop extends ValuationSubringData where
  valuationInProof_37 : SubringMapsCondition.ContainsSpecialLinearNumberField

structure ValuationDataValuationData_4 : Prop extends ValuationData_2 where
  valuationInProof_22 : SubringMapsCondition.UltrafilterSurjectiveCondition_3

structure DerivationConditionValuationData : Prop extends ValuationDataValuationData_4 where
  derivationCondition_6 : SubringMapsCondition.DerivationCondition_14

structure ValuationData_4 : Prop extends DerivationConditionValuationData where
  valuationInProof_20 : SubringMapsCondition.DerivationOpensConditionCondition

structure ValuationDataValuationData_3 : Prop extends ValuationData_4 where
  valuationInProof_21 : SubringMapsCondition.DegSubSummableDegData

structure ValuationData_3 : Prop extends ValuationDataValuationData_3 where
  valuationInProof_17 : SubringMapsCondition.CharZeroDerivationCondition_27

structure ValuationDataValuationData_6 : Prop extends ValuationData_3 where
  valuationInProof_28 : SubringMapsCondition.PrimeCharPCondition

structure ValuationSubringData_2 : Prop extends ValuationDataValuationData_6 where
  valuationInProof_29 : SubringMapsCondition.IsAlgClosedIntermediateField_2

structure BoundedDegreeValuationData : Prop extends ValuationSubringData_2 where
  boundedDegree_67 : SubringMapsCondition.BoundedDegreeImpl

structure ValuationData_6 : Prop extends BoundedDegreeValuationData where
  valuationInProof_27 : SubringMapsCondition.ComputableSizedCondition

structure ValuationDataValuationData_2 : Prop extends ValuationData_6 where
  valuationInProof_30 : SubringMapsCondition.CharZeroPointCondition_10

structure ValuationSubringData_3 : Prop extends ValuationDataValuationData_2 where
  valuationInProof_26 : SubringMapsCondition.CharZeroPointCondition_8

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
