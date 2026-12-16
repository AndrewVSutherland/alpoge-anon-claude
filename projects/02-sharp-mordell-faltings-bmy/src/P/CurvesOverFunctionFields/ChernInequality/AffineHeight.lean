import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.PlacesAndReductionData.HeightTransfer
import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.ChernInequality.GenusConditionCondition
import P.CurvesOverFunctionFields.ChernInequality.ModelConditionCondition

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical

structure SchemeBranchSmoothCurveIntegralData : Prop where
  aevalEqAlgebraMap : CardInjectiveSupportMonomialPrimes
  spanRange_3 : NormValuationMeanVData
  model : SkelGaussSumVertexParData
  form : SpaceContinuousOnCondition
  algebraicIndependentIdentity : ValuationDerivationCondition
  bundleInProof : NodalReduction.ArithmeticCondition_130
  tree : NodalReduction.FrameOffDiagCondition
  conn : MvPolynomialIsPreconnectedCondition
  nodal : GenusConditionEtaleCoordinates_2
  intermediateFieldAlgebraicNumbers : GenusConditionEtaleCoordinates
  insert : SkelParTheory.EtaleCoordinatesNewCondition
  refined : SkelParTheory.EtaleCoordinatesNewCondition_2
  family : FrameCondition_6
  toLexInProof_2 : GenusConditionSubmoduleCondition
  pairing : FrameDerivationCondition
  bundleInProof_2 : GenusConditionDerivationCondition
  derivativeCondition_2 : DerivativeCondition
  heightInProof_2 : GenusConditionDeltaCondition
  positivity : PositivityImpl
  height : Height.GenusConditionCondition_4
  sign : Height.GenusConditionCondition_3
  loc : ValuationSubringOverCondition_2
  connect : NodalReduction.FrameEtaleCoordinatesCondition
  approx : NodalReduction.IsHomogeneousSubalgebraCondition
  heightInProof : NodalReduction.FramePlaceCondition
  heightInProof_14 : NodalReduction.OffDiagCondition_2
  heightInProof_9 : NodalReduction.AlgebraMapCondition_17
  heightInProof_4 : NodalReduction.ValuationConditionCondition_8
  heightInProof_12 : NodalReduction.ValuationConditionValuationCondition_2
  heightInProof_6 : NodalReduction.ValuationConditionTranscendental
  heightInProof_13 : NodalReduction.ValuationConditionValuationCondition_4
  valuationCondition_5 : NodalReduction.ValuationCondition_7
  addZeroUnfold : VertexZpowNeZeroTheory.FrameGenusCondition
  bundleInProof_3 : VertexZpowNeZeroTheory.GenusConditionLinearIndependent
  bundleInProof_5 : VertexZpowNeZeroTheory.GenusConditionCondition_6
  heightInProof_5 : Height.EvalIdentityNeBotCondition
  heightInProof_10 : Height.SubmoduleIntegralIdentityCondition
  mvPolynomialInProof_271 : Height.PlaceSSupCondition
  heightInProof_7 : LieDerivativeTraces.PlaceValuationIdentityCondition_4
  heightInProof_8 : LieDerivativeTraces.PairSubCondition_2
  bundleInProof_4 : TopIdentityCondition
  heightInProof_15 : NodalReduction.ValuationConditionSumMaxCondition
  heightInProof_3 : NodalReduction.IsAlgebraicValuationCondition_2

def EvenAevalIdentityValuationData (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev IsPrimeTrdegCondition (K : Type) [Field K] : Type := EvenAevalIdentityValuationData K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def idealInclusion {ι : Type} [Fintype ι] (s : ι → K) : IsPrimeTrdegCondition K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def GeneralPositionImpl (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : EvenAevalIdentityValuationData K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, coeffEqSupport Ω c ∈ V

variable (L Ω) in
def EffectiveFormImpl (D : IsPrimeTrdegCondition K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, GeneralPositionImpl D V u → s / u ∈ V

variable (K) in
def ringHomBound (t : Ω) : IsPrimeTrdegCondition K := idealInclusion ![1, algebraMap Ω K t]

section MvPolynomialPolynomialConstBallData

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : PlaceImpl Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = n}

variable (Ω) in
def aMemB : EqnLocallyOpensToBaseData Ω F := .wittVector_11 fun P => -low s P

def detLog (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.aevalIff_4 ^ low s P))

variable (L) in
def affineHeightImpl (t : Ω) (P : PlaceImpl Ω F) : ℝ := -eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s P b.1)

def sInfValuationSubring (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end MvPolynomialPolynomialConstBallData

variable (L) (t : Ω) (x : K) (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ)

structure NumberFieldMvPolynomialCondition_9 [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (ringHomBound K t) (idealInclusion (algebraMap F K ∘ s)) = (aMemB Ω s).asIdealEqP
  rootIff_2 : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, coeffEqSupport Ω (l i) * s i → σ ≠ 0 ∧
      SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (sInfValuationSubring s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (idealInclusion (algebraMap F K ∘ s')) (idealInclusion (algebraMap F K ∘ s)) =
        (evalLePow Ω σ + aMemB Ω s).sum (fun P k => k * affineHeightImpl L s' t P) +
          arithmeticInProof_9 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s 1 b.1) σ * (aMemB Ω s').asIdealEqP
  hMulLeIdealInclusion : ∀ a : ℝ, (∀ P, a ≤ affineHeightImpl L s t P) → ∀ D, EffectiveFormImpl L Ω D → a * B (ringHomBound K t) D ≤ B (idealInclusion (algebraMap F K ∘ s)) D
  volume : 0 < (aMemB Ω s).asIdealEqP → ∃ c : ℝ, ∀ n : ℕ, SubmoduleSpanCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) ∧
    integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (idealInclusion (algebraMap F K ∘ s)) (idealInclusion (algebraMap F K ∘ s))) + c * (n + 1)

structure FinEffectiveFormFinsuppBundleData : Prop where
  symm : ∀ D D', B D D' = B D' D
  finInProof_2 : ∀ (S : EvenAevalIdentityValuationData K) D, EffectiveFormImpl L Ω D → 0 ≤ B (Finsupp.single S 1) D
  aevalEqAlgebraMap : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IrreducibleSubmoduleCondition Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → NumberFieldMvPolynomialCondition_9 L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def weierstrassPIdentity (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def TotalDegreeCondition_2 (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ weierstrassPIdentity G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def HermiteCondition (M : Fin ρ → IsPrimeTrdegCondition K) : Prop := ∀ V, Over L Ω V → ∀ i u, GeneralPositionImpl (M i) V u → TotalDegreeCondition_2 G e V i u

def BoundCondition (M : Fin ρ → IsPrimeTrdegCondition K) : Prop :=
  HermiteCondition L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', GeneralPositionImpl (M i) V u → TotalDegreeCondition_2 G e V i u' → u' / u ∈ V

variable {Ω}

def ValFrameCondition (D : IsPrimeTrdegCondition K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ GeneralPositionImpl D V u ∧ (u / c) • w ∈ weierstrassPIdentity G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def ArithmeticCondition_27 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  ElimInrCondition L t → ElimInrCondition Ω x → p L Ω K t x

def ArithmeticConditionCondition_7 : Prop := ArithmeticCondition_27 fun L _ K _ _ _ _ _ t x => ∃ B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ, FinEffectiveFormFinsuppBundleData L t x B

def BasisSubmoduleCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, BoundCondition L Ω G e M

def BasisBoundConditionCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ B, FinEffectiveFormFinsuppBundleData L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → IsPrimeTrdegCondition K) (D H : IsPrimeTrdegCondition K),
  BoundCondition L Ω G e M → HermiteCondition L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, EffectiveFormImpl L Ω E → 0 ≤ B H E) → 0 < B H H →
  ValFrameCondition L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end Arithmetic.Parshin
