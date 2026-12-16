module
public import P.ResidueConePoints.PrimewiseSpans.MatrixConditionCone
public import P.ResidueConePoints.PrimewiseSpans.CoeUnionPrimes
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisGeometryBaseChange.BaseChangeData.SubmoduleMaskElimMaskDataSmall
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
import P.PrimeDigitModels.DigitModelConstruction.Reindex
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.RationalPointApproximation.BoxShearEstimates.RankFuncCarrier
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.CoeUnionPrimesTheory

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SrcCompatAevalIffTgtData.exit {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.MatrixPosCardBitsData ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (rankLeMinpoly S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have hSLeSubmoduleCompletion : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.subalgebraInProof ω := hreg.2.1
  by_cases hValuationIdentity_3 : ∃ X₀ : MixedSampleSpace → expIdentity w.D q, IsUniformLocal X₀
  swap
  · have hZModIdentity_21 : ∀ X₀ : MixedSampleSpace → expIdentity w.D q, ¬ IsUniformLocal X₀ := fun X₀ hX => hValuationIdentity_3 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (hZModIdentity_21 E), fun X hX => absurd hX (hZModIdentity_21 X),
      fun X hX => absurd hX (hZModIdentity_21 X), fun X hX => absurd hX (hZModIdentity_21 X), fun X hX => absurd hX (hZModIdentity_21 X)⟩⟩
  obtain ⟨X₀, hValuationIdentity_3⟩ := hValuationIdentity_3
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have hG0Impl : 0 ≤ G := le_trans (by positivity) hSLeSubmoduleCompletion
  have hU₀ : IsUniformLocal fun o (_ : Unit) => X₀ o := submoduleIndepEquivGt_2 hValuationIdentity_3
  have hat := h (fun _ => X₀) hU₀
  have ht := lamMatrix w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, rEqZero, hfsImpl, hfd⟩ := hat.zModBound_6 hreg ht (by linarith) (by linarith)
  set Z₀ : MixedSampleSpace → Unit → 𝓞 L := fun o _ => w.submoduleInProof_5 β X₀ o with dependsOnInProof_13
  set z := projFixedByStabilizer Z₀ y with hz
  have hAlgebraicClosure : IsFixedByStabilizer Z₀ z := MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 Z₀ y
  have hfunImpl : IsDeterminedBy Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [dependsOnInProof_13, PairMemDomUpperData.submoduleInProof_5, ho]
  have hfix : IsFixedByStabilizer X₀ z := hAlgebraicClosure.mono hfunImpl
  have hDistStrictBound : dist y z ≤ 1 / S := hyz
  have hrc := w.matrixConditionEqMatrix z
  have hCastToBlocks : IsFixedByStabilizer X₀ (w.matrixInProof_12 z) := (w.matrixSubmoduleMatrix z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.expLeAdd] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (hNeInProof P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (hNeInProof P hP) hw⟩
    rw [← Finset.sum_mul, ω.expLeAdd, one_mul] at hlt
    linarith
  obtain ⟨P₀, hConj_17, hExistsOfLtLtOfLeOfNe⟩ := hP₀
  have hMemCoeIdentity_2 : P₀ ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 hConj_17)
  obtain ⟨E₀, distInProof_12⟩ := (ht.2.2 P₀ hConj_17).2.2.2
  have hd₀ := hfd P₀ hConj_17 E₀ distInProof_12
  rw [coneIdentity_26] at hd₀
  have hMatrixConditionIdentity := CoeUnionPrimesTheory.matrixConditionCone w.derivationInProof P₀ ((ha.1 P₀ hConj_17).1 ()) (IsUniformLocal.ackMembership distInProof_12.1 ())
  have hpr : radius (polynomialIff z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.pairNode P₀ hMemCoeIdentity_2) z _ hMatrixConditionIdentity
    have h2 : dist (w.resInProof (w.pairNode P₀ hMemCoeIdentity_2) z) (w.resInProof (w.pairNode P₀ hMemCoeIdentity_2) y) ≤ dist z y :=
      SubmoduleMaskElimMaskData.distBound_3 _ _ z y
    have h3 : dist (w.resInProof (w.pairNode P₀ hMemCoeIdentity_2) y) (w.derivationInProof.coneImpl P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← polynomialIdentityEqRes_4 w hMemCoeIdentity_2]
      exact hd₀
    have h4 := dist_triangle (w.resInProof (w.pairNode P₀ hMemCoeIdentity_2) z) (w.resInProof (w.pairNode P₀ hMemCoeIdentity_2) y)
      (w.derivationInProof.coneImpl P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact hDistStrictBound
    linarith
  have hYDistinct : dist y (w.matrixInProof_12 z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.matrixInProof_12 z) z = radius (polynomialIff z) := hrc.2.2
    have h2 := dist_triangle y z (w.matrixInProof_12 z)
    rw [dist_comm z (w.matrixInProof_12 z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have uniformPoints : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 uniformPoints
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt uniformPoints.le
  have hMulNonnegIdentity_18 : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have hmkImpl : ω.EvalGtNcardCondition s fun P => f P ≤ s := by
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (rEqZero P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have hCardEqStep : w.NameSpanChartKindData ω n a β X₀ (w.matrixInProof_12 z) (3 * (s + 1 / S)) (rankLeMinpoly S) (3 * (s + 1 / S)) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hmkImpl (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (submoduleConditionGt_3 hE)
    rw [coneIdentity_26] at hd
    calc dist (w.polynomialIdentity P (w.matrixInProof_12 z)) (w.derivationInProof.coneImpl P n a E)
        ≤ dist (w.polynomialIdentity P (w.matrixInProof_12 z)) (w.polynomialIdentity P y) + dist (w.polynomialIdentity P y) (w.derivationInProof.coneImpl P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.matrixInProof_12 z) y + f P := add_le_add (w.distBound_24 P (w.matrixInProof_12 z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have logHeightLeFinrank := eqvEqY hValuationIdentity_3 hCastToBlocks
  refine ⟨⟨locInProof_3 X₀ (w.matrixInProof_12 z), logHeightLeFinrank.1, fun X hX => ?_, fun X hX => logHeightLeFinrank.1.aevalEqU hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
    rw [locIdentity_6 hCastToBlocks g]
    have hN := (w.matrixConditionEqMatrix (g • z)).1
    rwa [w.matrixIdentity_155 g z] at hN
  · obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
    rw [locIdentity_6 hCastToBlocks g]
    refine ⟨g • y, hy.valuationStrictBound g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
    rw [locIdentity_6 hCastToBlocks g]
    exact locInProof_33 w hω (fun P hP => (ha.1 P hP).1 ()) hValuationIdentity_3 hCardEqStep g

theorem NeZeroSubmoduleZModDigitsData.unfoldEqv {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {ϱ : ℝ≥0} (hLamBound_3 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (submoduleZMod_124 : ∀ X : MixedSampleSpace → expIdentity w.D q, IsUniformLocal X → ∀ P ∈ ω.S, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.DigitsCondition P n τ E (w.submoduleInProof_5 β X))
    (h : Nonempty (w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε)) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω β q n a R B (e + 4 * ϱ * toFunToLex (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have hValueNonneg_22 : 0 ≤ 4 * (ϱ : ℝ) * toFunToLex (2 * τ') S := by
    unfold toFunToLex
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.topInProof_2, ζ.fix,
    fun X hX => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold PairMemDomUpperData.NameSpanChartKindData at hN ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hN le_rfl ?_
  intro P hP hQ E' hEImpl
  obtain ⟨E, hE⟩ := submoduleZMod_124 X hX P hP
  have d1 := hQ E hE
  have hpr := DigitsCondition.integralBoundEqZero hE hEImpl
  have hp0 : 0 ≤ τ := (ExportDependsOnTheory.valueNonneg_6 _).trans hE.2
  have differentiableOnEqExp : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := ZeroFreeHalfPlane.PairMemDomUpperData.distLeCard w.derivationInProof P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast hLamBound_3 m μ) (submoduleIndepEquivGt_2 hE.1) (submoduleIndepEquivGt_2 hEImpl.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [coneIdentity_25, coneIdentity_25] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : toFunToLex (τ + τ') (n * Real.log P) ≤ toFunToLex (2 * τ') S := by
    unfold toFunToLex
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) differentiableOnEqExp (by linarith)
    linarith
  have hValueNonneg_43 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.polynomialIdentity P (ζ.Y X)) (w.derivationInProof.coneImpl P n a E')
      ≤ dist (w.polynomialIdentity P (ζ.Y X)) (w.derivationInProof.coneImpl P n a E) + dist (w.derivationInProof.coneImpl P n a E) (w.derivationInProof.coneImpl P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * toFunToLex (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * toFunToLex (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * toFunToLex (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
