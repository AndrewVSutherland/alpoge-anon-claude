import P.CurvesOverFunctionFields.PlacesAndReductionData.TransitionMap

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def ValuationCondition_7 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), ValuationCharCharZeroOffDiagData L b → ValuationCoeffGenIdentityOffDiagData L b

def ValuationConditionCondition_5 : Prop := ValuationCondition_7

def ValuationConditionValuationCondition_2 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (ContinuousOnPtsCondition b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - coeffEqSupport Ω l) < 1)) ∧
  (ContinuousOnPtsCondition b w z → w z = 1 ∧ ContinuousOnPtsCondition b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → ContinuousOnPtsCondition b w (algebraMap Ω F u * z + algebraMap Ω F e))

def ArithmeticCondition_216 : Prop := ValuationConditionValuationCondition_2

def ValuationConditionValuationCondition_3 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b w z →
  (∀ p, w (aeval z p) = genIdentity b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), genIdentity b q = 1 ∧
    ∀ j, w (r j) = genIdentity b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def ValuationConditionCondition_34 : Prop := ValuationCondition_7 → ValuationConditionValuationCondition_3

def ValuationConditionTranscendental_2 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, ContinuousOnPtsCondition b w (AdjoinSimple.gen Ω z)

def ValuationConditionCondition_18 : Prop := ValuationCondition_7 → ValuationConditionTranscendental_2

def IsAlgebraicValuationCondition_2 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def ArithmeticCondition_246 : Prop := IsAlgebraicValuationCondition_2

def ValuationConditionIsAlgebraic : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), StrictDerivationCondition b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → StrictDerivationCondition b w

def ArithmeticCondition_218 : Prop := ValuationConditionIsAlgebraic

def ValuationConditionValuationCondition_6 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b w z → StrictDerivationCondition b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', ContinuousOnPtsCondition b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → StrictDerivationCondition b w)

def ValuationConditionCondition_19 : Prop := ValuationCondition_7 → ValuationConditionValuationCondition_3 → ValuationConditionIsAlgebraic → ValuationConditionValuationCondition_6

def IsHomogeneousSubalgebraCondition : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, StrictDerivationCondition b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def ArithmeticCondition_100 : Prop := ValuationCondition_7 → IsHomogeneousSubalgebraCondition

def ValuationConditionFiniteCondition_3 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), StrictDerivationCondition b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def ArithmeticCondition_335 : Prop := IsAlgebraicValuationCondition_2 → ValuationConditionIsAlgebraic → IsHomogeneousSubalgebraCondition → ValuationConditionFiniteCondition_3

def ValuationConditionTranscendental : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ GroundBasisCondition b v z

def ArithmeticCondition_255 : Prop := ValuationConditionTranscendental_2 → IsAlgebraicValuationCondition_2 → ValuationConditionValuationCondition_6 → ValuationConditionFiniteCondition_3 → ValuationConditionTranscendental

def DepSubalgebraEndDegreeDepData : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, ContinuousOnPtsCondition b (v i) (z i)) →
    ∃ (S : FintFieldAlgRedData L) (V : ValuationRedRedData F S) (e : S.ι ≃ ι), ValuationAlgebraMapInjRedData b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def SchemeSettingIsCMConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_3 → DepSubalgebraEndDegreeDepData

def ValuationConditionValuationCondition_9 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, StrictDerivationCondition b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def ArithmeticCondition_319 : Prop := IsHomogeneousSubalgebraCondition → ValuationConditionValuationCondition_9

def ValuationConditionFiniteCondition_2 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, StrictDerivationCondition b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    PeriodPairMatrixPrimData w₀ (univSup_5 v) (⊤ : Submodule K F)

def ArithmeticCondition_295 : Prop := ValuationConditionValuationCondition_9 → ValuationConditionFiniteCondition_2

def ValuationConditionFiniteCondition_4 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), StrictDerivationCondition b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → PeriodPairMatrixPrimData w₀ (univSup_5 v) (⊤ : Submodule K F)

def ArithmeticCondition_209 : Prop := NormValuationMeanVData → IsAlgebraicValuationCondition_2 → ValuationConditionIsAlgebraic → ValuationConditionFiniteCondition_3 → ValuationConditionFiniteCondition_2 → ValuationConditionFiniteCondition_4

def ValuationConditionValuationCondition_8 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → GroundBasisCondition b v z → PeriodPairMatrixPrimData ((v i).comap (algebraMap Ω⟮z⟯ F)) (univSup_5 v) (⊤ : Submodule Ω⟮z⟯ F)

def ArithmeticCondition_283 : Prop := ValuationConditionValuationCondition_6 → ValuationConditionFiniteCondition_4 → ValuationConditionValuationCondition_8

def ValuationConditionValuationCondition_5 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → GroundBasisCondition b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairMatrixPrimData b (univSup_5 v) W

def ValuationConditionCondition_13 : Prop := NormValuationMeanVData → ValuationCondition_7 → ValuationConditionValuationCondition_3 → ValuationConditionValuationCondition_8 → ValuationConditionValuationCondition_5

def ValuationConditionFiniteCondition : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), GroundBasisCondition b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def ArithmeticCondition_268 : Prop := ValuationConditionValuationCondition_3 → ValuationConditionValuationCondition_8 → ValuationConditionValuationCondition_6 → ValuationConditionFiniteCondition

def ValuationConditionValuationCondition_7 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → GroundBasisCondition b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def ArithmeticCondition_326 : Prop := ValuationConditionValuationCondition_3 → ValuationConditionFiniteCondition → ValuationConditionValuationCondition_6 → ValuationConditionValuationCondition_7

def ValuationConditionValuationCondition_10 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), ContinuousOnPtsCondition b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def ValuationConditionCondition_14 : Prop := ValuationCondition_7 → ValuationConditionValuationCondition_3 → ValuationConditionValuationCondition_10

def PolynomialIdentityCondition : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), ContinuousOnPtsCondition b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def GenConditionCondition : Prop := ValuationConditionValuationCondition_3 → ValuationConditionValuationCondition_6 → IsHomogeneousSubalgebraCondition → ValuationConditionTranscendental → ValuationConditionValuationCondition_8 → ValuationConditionValuationCondition_7 → ValuationConditionValuationCondition_10 → PolynomialIdentityCondition

def BoundedDegreeImpl : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def BoundedDegreeCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → PolynomialIdentityCondition → BoundedDegreeImpl

def ValuationConditionValuationCondition_4 : Prop := ValuationCondition_24 fun L Ω F _ _ _ _ _ b =>
  ∀ [IrreducibleSubmoduleCondition Ω F] (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairMatrixPrimData b w W

def BoundedDegreeCondition_10 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_3 → ValuationConditionValuationCondition_6 → IsHomogeneousSubalgebraCondition → ValuationConditionTranscendental → ValuationConditionValuationCondition_5 → BoundedDegreeImpl →
  ValuationConditionValuationCondition_4

def ArithmeticCondition_130 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ b : FieldPointAbsoluteValueStrictData L t, ValuationCharCharZeroOffDiagData L b.1

def ArithmeticConditionCondition_35 : Prop := NormValuationMeanVData → ArithmeticCondition_130

def ValuationConditionCondition_8 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  V.SchemeBranchSmoothCurveIntegralData b

def ValuationConditionCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_6 → ValuationConditionCondition_8

def ValuationConditionSubmoduleCondition_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  PeriodPairMatrixPrimData b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def ArithmeticCondition_322 : Prop := NormValuationMeanVData → ValuationConditionValuationCondition_4 → ValuationConditionCondition_8 → ValuationConditionSubmoduleCondition_3

def ValuationConditionPolynomial_3 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, genIdentity b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def ValuationConditionCondition_23 : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_3 → ValuationConditionFiniteCondition → ValuationConditionPolynomial_3

def ValuationConditionPlaceCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.CoeffEvalCondition f β → V.CoeffEvalCondition a β) ∧ (∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - coeffEqSupport Ω l) < 1 → ∃ l' : L, w (a - coeffEqSupport Ω l') < 1

def ValuationConditionCondition_15 : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionCondition_8 → ValuationConditionPolynomial_3 → ValuationConditionPlaceCondition

def SubmonoidIsLocalizationCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f → V.AlgebraMapSubringSelfOffDiagData b f

def ArithmeticAbelianHeightsCondition_45 : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionCondition_8 → ValuationConditionPlaceCondition → SubmonoidIsLocalizationCondition

def FiniteDimensionalNormCondition : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def ArithmeticCondition_269 : Prop := FiniteDimensionalNormCondition

def MatrixPolynomialCondition : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def ArithmeticCondition_286 : Prop := FiniteDimensionalNormCondition → MatrixPolynomialCondition

def SubmoduleSpanCondition_18 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), genIdentity b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, genIdentity b (p k j) ≤ univSup_5 V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def LamConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionValuationCondition_3 → IsHomogeneousSubalgebraCondition → ValuationConditionValuationCondition_8 → ValuationConditionCondition_8 → SubmoduleSpanCondition_18

def ValuationConditionPolynomial_2 : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, GroundBasisCondition b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), InlConditionLamCondition b p p' ∧ InlConditionLamCondition b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def ValuationConditionCondition_35 : Prop := ValuationCondition_7 → ValuationConditionValuationCondition_3 → ValuationConditionCondition_8 → MatrixPolynomialCondition → SubmoduleSpanCondition_18 → ValuationConditionPolynomial_2

def PolynomialAlgebraMapCondition_2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : PlaceImpl k F) (_ : x.oneLeFinrank 0 f ∧ x.val f = c), x.valuationIdentity a = p.rootMultiplicity c - q.rootMultiplicity c

def ArithmeticCondition_221 : Prop := CardInjectiveSupportMonomialPrimes → PolynomialAlgebraMapCondition_2

def ValuationPolynomialCondition_2 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), ValuationCharCharZeroOffDiagData L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), InlConditionLamCondition b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def ValuationConditionCondition_21 : Prop := ValuationCondition_7 → ValuationPolynomialCondition_2

def ModelValuationSubringFieldAdjoinData : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), GroundBasisCondition b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : PlaceImpl Ω F) (_ : x.oneLeFinrank 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.valuationIdentity a =
    ∑ᶠ (β : S.endInProof) (_ : V.CoeffEvalCondition f β ∧ V.ev β f = l), β.2.valuationIdentity (V.red β.1 a)

def TowerConstantsCondition : Prop := CardInjectiveSupportMonomialPrimes → ValuationCondition_7 → ValuationConditionValuationCondition_2 → ValuationConditionCondition_8 → ValuationConditionPolynomial_2 → PolynomialAlgebraMapCondition_2 → ValuationPolynomialCondition_2 → ModelValuationSubringFieldAdjoinData

def ValuationConditionSumMaxCondition : Prop := ValuationCondition_29 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, GroundBasisCondition b V.v f →
  (evalLePow Ω f).sumMax = ∑ i, (evalLePow L (V.red i f)).sumMax

def ArithmeticCondition_303 : Prop := CardInjectiveSupportMonomialPrimes → ValuationConditionValuationCondition_2 → ValuationConditionCondition_8 → ModelValuationSubringFieldAdjoinData → ValuationConditionSumMaxCondition

end Arithmetic.FunctionFieldCurves.NodalReduction
