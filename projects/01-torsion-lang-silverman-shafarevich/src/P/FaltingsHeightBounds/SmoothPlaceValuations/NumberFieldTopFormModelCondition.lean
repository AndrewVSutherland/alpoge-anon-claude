module
public import P.FaltingsHeightBounds.GaussValuationResidues.Points
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.SmoothModelIsProperCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Neron Dual Matrix
open scoped NNReal ENNReal

def AdditiveToMulCondition {K Ω : Type} [Field K] [Field Ω] {A : AbelianVariety K} {i : K →+* Ω} (P : A.points i)
    (χ : A.functionField →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def PointsAlgebraMapCondition_2 {K : Type} [Field K] (A : AbelianVariety K) (n : ℕ) (φ : A.functionField →ₐ[K] A.functionField) : Prop :=
  ∃ P : A.points (algebraMap K A.functionField), AdditiveToMulCondition P (RingHom.id _) ∧ AdditiveToMulCondition (n • P) (φ : _ →+* _)

def PointsAlgebraMapCondition {K F : Type} [Field K] [Field F] [Algebra AlgebraicClosureCarrier F] (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier)
    (ψ : A.functionField →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicClosureCarrier Φ) (i₁ i₂ μ : F →ₐ[AlgebraicClosureCarrier] Φ)
    (P Q : A.points ((algebraMap AlgebraicClosureCarrier Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), IsCompositumAlgebraMapCondition_2 i₁ i₂ ∧ LetIToAlgebraCondition μ i₂ ∧
    AdditiveToMulCondition P ((i₁ : F →+* Φ).comp ψ) ∧ AdditiveToMulCondition Q ((i₂ : F →+* Φ).comp ψ) ∧
    AdditiveToMulCondition (P + Q) ((μ : F →+* Φ).comp ψ) ∧ AlgebraMapCondition_16 φ x) ∧
  ∃ (ι : F →ₐ[AlgebraicClosureCarrier] F) (P : A.points ((algebraMap AlgebraicClosureCarrier F).comp a)), AdditiveToMulCondition P ψ ∧
    AdditiveToMulCondition (-P) ((ι : F →+* F).comp ψ)

def PointsImpl.AlgHomCondition {K F : Type} [Field K] [Field F] [Algebra AlgebraicClosureCarrier F] (G : PointsImpl F) (A : AbelianVariety K)
    (ψ : A.functionField →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[AlgebraicClosureCarrier] F), PointsAlgebraMapCondition_2 A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id AlgebraicClosureCarrier F)

structure AbelianVarietyPointsAlgebraMapToData [Algebra AlgebraicClosureCarrier ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F]
    {g M : ℕ} {A : AbelianVariety K} {a : K →+* AlgebraicClosureCarrier} (u : (Fin g → ℂ) →+ A.points ((algebraMap AlgebraicClosureCarrier ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : CharZeroDerivationRankGermData g M → E) (ψ : A.functionField →+* F) (j : F →ₐ[AlgebraicClosureCarrier] E) :
    Prop where
  closure : IsCompositumAlgebraMapCondition a ψ
  back : Nonempty (E →ₐ[AlgebraicClosureCarrier] F)
  point : ∀ z ev, ExpCondition_5 τ x z ev → AdditiveToMulCondition (u z) (((ev.comp j : F →ₐ[AlgebraicClosureCarrier] ℂ) : F →+* ℂ).comp ψ)

def MetricDistPData : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : AbelianVariety K) (i : K →+* Ω),
  (∀ χ : A.functionField →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.points i, AdditiveToMulCondition P χ) ∧
  (∀ (P : A.points i) χ, AdditiveToMulCondition P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', AdditiveToMulCondition P χ' → χ' = χ) ∧
  (∀ P : A.points i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, AdditiveToMulCondition P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.pointsInProof l h) ∧
    ∀ (P : A.points i) χ, AdditiveToMulCondition P χ → AdditiveToMulCondition (A.pointsInProof l h P) (l.comp χ)

def TopologicalSpaceNoetherianSpace : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def NumberFieldAbelianVarietyCondition_9 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (𝒩 : SmoothModel A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.functionField, 𝒩.localRing z = O ∧
    IsSmoothPlace K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def NumberFieldAbelianVarietyCondition_5 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (𝒩 : SmoothModel A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → SurjectiveLocallyQuasiFinite 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.functionField)
    (m : ℕ) (φ : A.functionField →ₐ[K] A.functionField), 0 < m ∧ 𝒩.localRing z = O ∧ IsSmoothPlace K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ PointsAlgebraMapCondition_2 A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def SubalgebraValuationCondition : Prop := NumberFieldCondition_15 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FieldPointAbsoluteValueStrictData) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.HermiteCondition a w → CommGroupTopologicalSpaceOpenData w O T → BijectiveOfRealCondition L T →
    (∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → ArithmeticCondition_4 s v ∧ OrthonormalCondition v (ψ ∘ T)

def SubalgebraValuationCondition_4 : Prop := NumberFieldCondition_15 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : FieldPointAbsoluteValueStrictData) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.HermiteCondition a w → CommGroupTopologicalSpaceOpenData w O T → BijectiveOfRealCondition L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[AlgebraicClosureCarrier] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ filterInProof_3 v (ν ^ j) = v ∧
      ArithmeticCondition_4 s v ∧ OrthonormalCondition v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def TagCondition_2 : Prop := ArithmeticAbelianHeightsCondition_143 fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier) (m : ℕ) u, AbelianVarietyMatrixPointsIntCast A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F) (ψ : A.functionField →+* F) (j : F →ₐ[AlgebraicClosureCarrier] E),
      AbelianVarietyPointsAlgebraMapToData (g := g) u τ x ψ j

def MatrixReindexCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelAlgebraMapCondition τ →
  SiegelAlgebraMapCondition (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def ArithmeticAbelianHeightsCondition_125 : Prop := ArithmeticAbelianHeightsCondition_143 fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicClosureCarrier Φ)
  (i₁ i₂ : E →ₐ[AlgebraicClosureCarrier] Φ) (φ : Φ) (x : Fin (g + g) → Φ), IsCompositumAlgebraMapCondition_2 i₁ i₂ ∧ AlgebraMapCondition_16 φ x

def NumberFieldAbelianVarietyCondition_10 : Prop := ArithmeticAbelianHeightsCondition_143 fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra AlgebraicClosureCarrier F] (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier) u (ψ : A.functionField →+* F) (j : F →ₐ[AlgebraicClosureCarrier] E), 0 < g →
    AbelianVarietyPointsAlgebraMapToData (a := a) u τ x ψ j → PointsAlgebraMapCondition A a ψ g

def AbelianVarietyFunctionFieldCondition_2 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra AlgebraicClosureCarrier F] (A : AbelianVariety K) (a : K →+* AlgebraicClosureCarrier)
  (ψ : A.functionField →+* F) (g : ℕ), IsCompositumAlgebraMapCondition a ψ → PointsAlgebraMapCondition A a ψ g → ∃ G : PointsImpl F, G.AlgHomCondition A ψ

def PrimeCharPCondition_13 : Prop := ArithmeticAbelianHeightsCondition_39 fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra AlgebraicClosureCarrier Φ]
  (i₁ i₂ : F →ₐ[AlgebraicClosureCarrier] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), RelIndexCondition φ x → IsCompositumAlgebraMapCondition_2 i₁ i₂ → AlgebraMapCondition_16 φ' x' →
    G.ContDiffOnCondition φ x

def IntermediateFieldNumberField_3 (P : ∀ (K : IntermediateField ℚ AlgebraicClosureCarrier) [NumberField K] (A : AbelianVariety K),
    TopFormModel K A.functionField A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ AlgebraicClosureCarrier) [NumberField K] (A : AbelianVariety K) m, m.Regular → P K A m

def SubComapBoundInfLeDepData : Prop := IntermediateFieldNumberField_3 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F)
  (ψ : A.functionField →+* F) (G : PointsImpl F), IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ ∧
    ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.ContDiffOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.AlgHomCondition A ψ

def RegularOnValuationCondition : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicClosureCarrier F] (s : FieldPointAbsoluteValueStrictData) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t → RegularOn AlgebraicClosureCarrier {y | v y ≤ 1} (natDegreeIdentity AlgebraicClosureCarrier φ x) → t ≤ 1) ∧
  (ValuationSubringRegularOnCondition φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : FieldPointAbsoluteValueStrictData, s'.v n * valuationInProof_3 s' φ x ≤ 1)

def PosMatrixSubData {K F : Type} [Field K] [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} (a : K →+* AlgebraicClosureCarrier) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : FieldPointAbsoluteValueStrictData, s.v (a c) * valuationInProof_3 s φ x ≤ 1

def FunctionFieldAlgebraMapCondition_2 : Prop := IntermediateFieldNumberField_3 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F)
  (ψ : A.functionField →+* F), IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ ∧ ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : SmoothModel A (𝓞 K), SurjectiveLocallyQuasiFinite 𝒩 ∨ IsProper 𝒩.hom → PosMatrixSubData (algebraMap K AlgebraicClosureCarrier)
      (𝒩.multipliersInProof (m.algebraMapCoeff K A.functionField)) (ψ m.coeff) fun j => ψ (m.coord j)

def TopFormModelCoeffCondition : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : TopFormModel L K g),
  ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K), c ≠ 0

def TopFormModelSubmoduleCondition : Prop := NumberFieldCondition_15 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : TopFormModel L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → PosMatrixSubData a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → EventuallyDegreeBelowCondition m H →
    DegreeBelowInProof m (𝔞 : Set L) H

def NumberFieldTopFormModelCondition_21 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
  (𝔞 : Set L) (H : ℝ), EventuallySmoothMultipliersCondition m → (∃ c ∈ smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K), c ≠ 0) →
    smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K) ⊆ 𝔞 → DegreeBelowInProof m 𝔞 H → EventuallyDegreeBelowCondition m H

end Arithmetic.AbelianHeights.SmoothPlaces
