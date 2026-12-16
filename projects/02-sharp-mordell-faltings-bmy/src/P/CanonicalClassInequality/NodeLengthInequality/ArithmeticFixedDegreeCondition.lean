import P.CanonicalClassInequality.NodeLengthInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def SubmoduleCondition_80 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0), SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def SubmoduleSpanCondition_30 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (mvPolynomialSubring d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : FieldPointAbsoluteValueStrictData L t → (Fin ρ → Ω) → ℝ≥0,
    SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ tailGt b.1 d

def PrimesENNRealCondition : Prop := SubmoduleCondition_80 fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → AlgebraMapCondition_13 ν κ

def SubmoduleConditionMatrixCondition_2 : Prop := SubmoduleCondition_80 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  SubmoduleSpanCondition_2 (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  SubmoduleColIdentityCondition (logInProof ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      logInProof ν Ξ b ≤ logLeNatAbs (b.1 m'.det) - logLeNatAbs (b.1 m.det)

def AddLeMaxMulLeMulLeData : Prop := SubmoduleCondition_80 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) Ξ.mulVecLin ⊤) U ≤ eNNRealLeBall (logInProof ν Ξ)

def SubmoduleIntegralIdentityCondition_2 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), SubmoduleSpanCondition_2 ν W → (∀ U ≤ W, integralIdentity_2 ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (polynomialIdentity_2 (Ω := Ω) ν e i) ≤ k + ε

def SubmoduleConditionMatrixCondition_3 : Prop := SubmoduleCondition_80 fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, ConstVarSaturationData ν ε m) ∧ ∑ i, polynomialIdentity_2 (Ω := Ω) ν ε i = integralIdentity_2 ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, ConstVarSaturationData ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ SubmoduleColIdentityCondition (fun b => -logLeNatAbs (b.1 (m b i i))) ∧
      eNNRealLeBall (fun b => -logLeNatAbs (b.1 (m b i i))) = polynomialIdentity_2 (Ω := Ω) ν ε i

def RangeBoundTopCondition_4 : Prop := SubmoduleCondition_80 fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), AlgebraMapCondition_13 ν κ → 0 < ε →
  ∃ ν' : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0, SubmoduleSpanCondition_2 ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ AlgebraMapCondition_13 ν' κ ∧
    (∀ i, 0 ≤ polynomialIdentity_2 (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    integralIdentity_2 ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (polynomialIdentity_2 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def SubmoduleConditionMatrixCondition : Prop := SubmoduleCondition_80 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → AlgebraMapCondition_13 ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : FieldPointAbsoluteValueStrictData L t → (Fin (n + 1) → Ω) → ℝ≥0), SubmoduleSpanCondition_2 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ AlgebraMapCondition_13 ν' κ' ∧
      (∀ i, 0 ≤ polynomialIdentity_2 (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      integralIdentity_2 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ eNNRealLeBall (logInProof ν Ξ) + ε

def SubmoduleDetCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : FieldPointAbsoluteValueStrictData L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ CharZeroIntermediateFieldCondition ν P a ε

def CharZeroIsHomogeneousCondition_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, GeneralPositionImpl D V u) ∧
  (∀ D u, GeneralPositionImpl D V u → u ≠ 0 ∧ GeneralPositionImpl (-D) V u⁻¹ ∧ (∀ u', GeneralPositionImpl D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', GeneralPositionImpl D' V u' → GeneralPositionImpl (D + D') V (u * u') ∧ GeneralPositionImpl (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (GeneralPositionImpl D V u → GeneralPositionImpl ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → GeneralPositionImpl ((n : ℚ) • D) V (u ^ n) → GeneralPositionImpl D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (GeneralPositionImpl (idealInclusion s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def GeneralPositionAlgebraMapCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (H N : IsPrimeTrdegCondition K)
  (c : FieldPointAbsoluteValueStrictData L t → Ω), EffectiveFormCondition L Ω B H → (∀ b, c b ≠ 0) → SubmoduleColIdentityCondition (fun b => -logLeNatAbs (b.1 (c b))) →
  (∀ b V, ValuationConditionConjCondition b.1 V → ∀ u, GeneralPositionImpl N V u → algebraMap Ω K (c b) / u ∈ V) →
    eNNRealLeBall (fun b => -logLeNatAbs (b.1 (c b))) * B H (ringHomBound K t) ≤ B H N

def BasisBoundConditionCondition_2 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ B, FinEffectiveFormFinsuppBundleData L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → IsPrimeTrdegCondition K), BoundCondition L Ω G e M →
    EffectiveFormCondition L Ω B (M (.last _)) ∧ EffectiveFormCondition L Ω B (M (.last _) + M (Fin.last r).castSucc)

def NumberFieldSubalgebraCondition_7 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def SubmoduleSpanCondition_14 : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def ValuationSubringOverCondition_7 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationConstFilterParData L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (matrixIdentity_10 A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def SubmoduleCondition_62 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (FieldPointAbsoluteValueStrictData L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (submoduleAddSubmonoid K (r + 1)) → IsPrimeTrdegCondition K → IsPrimeTrdegCondition K → IsPrimeTrdegCondition K →
      Prop) : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationConstFilterParData L t x A A' → ∀ r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases,
  submoduleInProof_7 A A' κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases → p L Ω K t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases

def MeasurableSpaceMeasureCondition_4 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationConstFilterParData L t x A A' → ∀ (r n : ℕ) κ
  (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) IsOpenIsConnectedCondition MatrixPderivGtNotAndCases, s ≠ 0 →
  submoduleInProof_7 A A' κ ν P G (idealInclusion s) IsOpenIsConnectedCondition MatrixPderivGtNotAndCases → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : FieldPointAbsoluteValueStrictData L t → (Fin n → Ω) → ℝ≥0),
  SubmoduleSpanCondition_2 ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → AlgebraMapCondition_13 ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), submoduleInProof_7 A A' κ' ν' P' G' (idealInclusion s + (k : ℚ) • ringHomBound K t) IsOpenIsConnectedCondition MatrixPderivGtNotAndCases

def SubmoduleConditionCondition_22 : Prop := SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases => ValFrameCondition L t x G D

def SubmoduleConditionSubmoduleCondition_2 : Prop := SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases =>
  Submodule.span K (G : Set (submoduleAddSubmonoid K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (submoduleAddSubmonoid K (r + 1)), CastSuccLastCondition ε e

def SubmoduleConditionBoundCondition : Prop := SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases => ∀ ε e m M, CastSuccLastCondition ε e → ConstVarSaturationData ν ε m →
  BoundCondition L Ω G e M → ∀ b V, ValuationConditionConjCondition b.1 V → (∀ u, GeneralPositionImpl (M (.last _) - D) V u ↔ GeneralPositionImpl (IsOpenIsConnectedCondition - MatrixPderivGtNotAndCases) V u) ∧
    (∀ (i : Fin (r + 1)) u, (GeneralPositionImpl (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (GeneralPositionImpl (MatrixPderivGtNotAndCases - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, CharZeroIntermediateFieldCondition ν P a ε → (b.1 a = 1 → GeneralPositionImpl MatrixPderivGtNotAndCases V 1) → ∀ i : Fin r,
      GeneralPositionImpl (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def SubmoduleConditionDetCondition : Prop := SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases => ∀ B z, FinEffectiveFormFinsuppBundleData L t x B → LamLowDepData L t B D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases z →
  ∀ ε e M, ε.det ≠ 0 → CastSuccLastCondition ε e → BoundCondition L Ω G e M →
    B IsOpenIsConnectedCondition (M (.last _) - D) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition ∧ B (ringHomBound K t) (M (.last _) - D) = B (ringHomBound K t) IsOpenIsConnectedCondition ∧
    (∀ i : Fin (r + 1), B IsOpenIsConnectedCondition (M i.castSucc - D) = polynomialIdentity_2 (Ω := Ω) ν ε i * B (ringHomBound K t) IsOpenIsConnectedCondition ∧
      B (ringHomBound K t) (M i.castSucc - D) = 0) ∧
    ∀ a, CharZeroIntermediateFieldCondition ν P a ε → (∀ b : FieldPointAbsoluteValueStrictData L t, b.1 a = 1 → ∀ V, ValuationConditionConjCondition b.1 V → GeneralPositionImpl MatrixPderivGtNotAndCases V 1) →
      B IsOpenIsConnectedCondition IsOpenIsConnectedCondition - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def PrimeCharPCondition_11 : Prop := SubmoduleCondition_62 fun L Ω K _ _ _ _ _ t x r ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases => ∀ B z, FinEffectiveFormFinsuppBundleData L t x B → LamLowDepData L t B D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases z →
  (∀ i, 0 ≤ polynomialIdentity_2 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B IsOpenIsConnectedCondition IsOpenIsConnectedCondition ≤ integralIdentity_2 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (ringHomBound K t) IsOpenIsConnectedCondition + 3 * z

def GroundConditionCondition_5 : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleSpanCondition_30
def GroundConditionCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → PrimesENNRealCondition
def OpensConditionArithmeticCondition : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleConditionMatrixCondition_2
def GroundConditionCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleConditionMatrixCondition_2 → AddLeMaxMulLeMulLeData
def GroundConditionCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleIntegralIdentityCondition_2
def GroundConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleConditionMatrixCondition_3
def GroundCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → SubmoduleConditionMatrixCondition_3 → RangeBoundTopCondition_4
def ArithmeticConditionCondition_39 : Prop := SchemeBranchSmoothCurveIntegralData → AddLeMaxMulLeMulLeData → SubmoduleIntegralIdentityCondition_2 → RangeBoundTopCondition_4 → SubmoduleConditionMatrixCondition
def ArithmeticConditionCondition_34 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → SubmoduleDetCondition
def ArithmeticConditionCondition_61 : Prop := CharZeroIsHomogeneousCondition_2
def ArithmeticConditionCondition_54 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → GeneralPositionAlgebraMapCondition
def ArithmeticConditionCondition_60 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → BasisBoundConditionCondition_2
def ArithmeticCondition_129 : Prop := NumberFieldSubalgebraCondition_7
def ArithmeticValuationCondition : Prop := SubmoduleSpanCondition_14
def ArithmeticCondition_250 : Prop := SubElimCondition.CharZeroIntermediateFieldCondition_10 → NumberFieldSubalgebraCondition_7 → SubmoduleSpanCondition_14 → ValuationSubringOverCondition_7
def ArithmeticCondition_265 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → MeasurableSpaceMeasureCondition_4
def ArithmeticCondition_245 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → ValuationSubringOverCondition_7 → SubmoduleConditionCondition_22
def ArithmeticCondition_325 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → SubmoduleConditionSubmoduleCondition_2
def ArithmeticCondition_290 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → SubmoduleConditionBoundCondition
def ArithmeticCondition_264 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → SubmoduleConditionMatrixCondition_3 → GeneralPositionAlgebraMapCondition → BasisBoundConditionCondition_2 → SubmoduleConditionBoundCondition → SubmoduleConditionDetCondition
def ArithmeticFixedDegreeCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → BasisSubmoduleCondition → BasisBoundConditionCondition → SubmoduleConditionMatrixCondition_3 → SubmoduleDetCondition → SubmoduleConditionCondition_22 → SubmoduleConditionSubmoduleCondition_2 →
  SubmoduleConditionDetCondition → PrimeCharPCondition_11

end Arithmetic.Parshin.CanonicalClassInequality
