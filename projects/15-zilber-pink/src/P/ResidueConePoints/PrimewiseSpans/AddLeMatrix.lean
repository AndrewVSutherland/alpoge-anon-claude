module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
import P.GaloisPrimeEstimates.ModulusChanges.LogBound
import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.RationalPointApproximation.RationalPointSteps.ToExt2
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.ResidueConePoints.ProfileSpans.SumLeMatrix
import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
import P.ResidueConePoints.PrimewiseSpans.InlIdentity
import P.ResidueConePoints.PrimewiseSpans.DistEqCone
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.GaloisPrimeEstimates.ParameterInequalities.LogBound
import P.GaloisPrimeEstimates.ParameterInequalities.ExistsLift
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

private theorem coreEqRes_2 (W : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (evalFinrankIdentity : FamElimInrDepNilData) :
    (W.core P).evalEqZero_2 (evalFinrankIdentity.existsCharZeroIsAlgClosed (W.core P).W') = evalFinrankIdentity.existsCharZeroIsAlgClosed (W.A.res P) := by
  unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
  rw [Core.submoduleLocEq]
  congr 1
  exact (W.core P).F _ (submoduleCondition _)

private theorem coneLeMatrix_9 (W : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, MeasurableCondition n (a i))
    {E : ν → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o i => E i o) (evalFinrankIdentity : FamElimInrDepNilData) :
    -(∑ i, Cone.eNNRealLeMetric P n (a i)) ≤ conePairing (W.lNeCard P n a E) (evalFinrankIdentity.existsCharZeroIsAlgClosed (W.A.res P)) := by
  rw [W.coreIdentity P h7, ← coreEqRes_2 W P evalFinrankIdentity, ((W.core P).isometryDistEqEq_2 _ _).1]
  exact Cone.sumLeMatrix (W.sys P h7) ha hE evalFinrankIdentity

private theorem updateGtIsUnitOneGt {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → MixedSampleSpace → ZMod m} (hE : IsUniformLocal fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    IsUniformLocal fun o α => submoduleZMod_3 E i j' s α o := by
  have h := ArithmeticProofFramework.Ultralimits.CombToNNRealTheory.updateGt hE hij (isUnit_one (M := ZMod m)) s
  simpa only [submoduleZMod_3, one_mul] using h

private theorem topIdentity_60 {K : Type} [Field K] (W : GaussianGeometry K) (evalFinrankIdentity : FamElimInrDepNilData) :
    radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) = radius (evalFinrankIdentity.top W) := by
  have hnt : evalFinrankIdentity.existsCharZeroIsAlgClosed W ⊞₂ evalFinrankIdentity.top W = 0 := LevelLift.topEqZero (W := W) evalFinrankIdentity
  have hsq : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) ^ 2 + radius (evalFinrankIdentity.top W) ^ 2 + 2 * conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W) = 0 := by
    rw [← powEqMatrix, hnt, valueEqZero_8]; ring
  have hip := matrixLeMul (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W)
  have hgeImpl : -(radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) * radius (evalFinrankIdentity.top W)) ≤ conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W) := by
    linarith [neg_abs_le (conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed W) (evalFinrankIdentity.top W))]
  have h1 : (radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) - radius (evalFinrankIdentity.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed W) - radius (evalFinrankIdentity.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem fieldSimpLeAntisymm {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L}
    {y : w.W.M.F} {r : ℕ} (hy : IsIntegerStepWithin y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    StepLogCondition y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have hdivImpl : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [hdivImpl]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have completionEqZero : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast completionEqZero) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem logLePow_49 {X S B T c SizedSubringUnivDescPochhammerClass algebraMapIdentity_8 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : SizedSubringUnivDescPochhammerClass ≤ B) (hDy : algebraMapIdentity_8 ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    SizedSubringUnivDescPochhammerClass + algebraMapIdentity_8 + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have hClosedBallMembership : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have differentiableOnEqExp : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have hLogNonneg : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have varsX : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [varsX]
    nlinarith only [h1, hm1]
  have hcXImpl : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right hcXImpl hS0.le
    exact mul_le_mul this differentiableOnEqExp hLogNonneg (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have hT0Impl : 0 ≤ T := hc0.trans hc
  have h3 : algebraMapIdentity_8 ≤ X * (X + 1) := hDy.trans (mul_le_mul hcXImpl (by linarith only [hT]) (by linarith only [hT0Impl]) hClosedBallMembership)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have b1Impl : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have b2Impl : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left b1Impl hClosedBallMembership
      nlinarith only [this]
    nlinarith only [a1, b1Impl, b2Impl, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg hClosedBallMembership 8]

private theorem mulBoundInProof_255 {X S CoeffWeightedHomogeneousComponent T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (coefficientNormInProof : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (boundedDegree_138 : CoeffWeightedHomogeneousComponent ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * CoeffWeightedHomogeneousComponent / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have hClosedBallMembership : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hT0Impl : 0 < T := by linarith only [coefficientNormInProof]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * CoeffWeightedHomogeneousComponent ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * CoeffWeightedHomogeneousComponent ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left boundedDegree_138 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos hClosedBallMembership 11]
  have h5 : c * CoeffWeightedHomogeneousComponent * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, hT0Impl]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

theorem addLeMatrix_4 (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D) :
    ∀ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -rangeIoi_3 n b - 10 * (e₁ + 3) * T ≤ conePairing (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro evalFinrankIdentity htop v
  have hT := hI.hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith only [hT]
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have hLe_85 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk3]) hε0.le
      linarith only [h5, hI.hε]
  have hOneLeMatrix : 1 ≤ matrixInProof_20 := by linarith only [hI.hMatrixBound_4]
  have hR1 : 1 ≤ R := by linarith only [hI.hMatrixLeR, show 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hO1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have hCardEqBy_18 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, hO1]
  have schemeInProof_20 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.cardEqFinrank, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have hCardEqBy_31 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, schemeInProof_20]; push_cast; linarith only [hI.hcard]
  have hnN : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) = radius (evalFinrankIdentity.top w.W) := topIdentity_60 _ evalFinrankIdentity
  have hValueNonnegIdentity_4 : 0 ≤ radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := valueNonneg _
  have hPowIdentity_142 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have hByIdentity_56 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ≤ T := by
    have realInProof_81 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ hValueNonnegIdentity_4 (by linarith only [hT]) two_ne_zero).1 (hPowIdentity_142.trans realInProof_81)
  have hMatrixEqCoefficientNorm : 1 ≤ matrixInProof_20 * T := by nlinarith only [hOneLeMatrix, coefficientNormInProof]
  have hMatrixEqBy_5 : matrixInProof_20 * T ≤ R := by
    have : matrixInProof_20 * T ≤ (matrixInProof_20 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [hMatrixEqCoefficientNorm]) hMatrixEqCoefficientNorm
    linarith only [this, hI.hMatrixLeR, show (matrixInProof_20 * T) ^ 2 = matrixInProof_20 ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with hAlgebraMapEqEval
  have hB0 : 0 ≤ B := le_trans (w.heightNonneg (hI.hfin v)) (hI.hD v)
  have hPowLtPowIffRight : 100 ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hB0, hT]
  have hClosedBallMembership : 0 < X := by linarith only [hPowLtPowIffRight]
  have isometryInProof_8 : T ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hB0]
  have hBX : B ≤ X := by linarith only [hAlgebraMapEqEval, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with castSuccInProof_5
  have he'0 : 0 < e' := by positivity
  have cardInProof_134 : e' ≤ 1 := by
    rw [castSuccInProof_5, div_le_one (by positivity)]; linarith only [hPowLtPowIffRight]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have realInProof_58 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have hIndexEqMulLeMulLeft : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, hPowLtPowIffRight]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [realInProof_58, hPowLtPowIffRight])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with hAddIdentity_8
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) realInProof_58
  set S : ℝ := 200 * X ^ 3 with hSdef
  have hS0 : 0 < S := by positivity
  have varsX : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [hPowLtPowIffRight])
    nlinarith only [this, hClosedBallMembership]
  have hLamMembership := algebraMapInProof_14 w evalFinrankIdentity coefficientNormInProof he'0 cardInProof_134 hByIdentity_56
  obtain ⟨y, xEqZero, subringIdentity_57, hDy, hdy, -⟩ := w.heightLeDist hLamMembership hValueNonneg
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [castSuccInProof_5]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) isometryInProof_8 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hPowLtPowIffRight])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hPowLtPowIffRight])
    rw [h1, hSdef]
    nlinarith only [h2, h3, h4, hClosedBallMembership]
  have hRes : StepLogCondition y δ S := unfoldTopUnique subringIdentity_57 hyS
  have mulRightInProof : StepLogCondition (D.z v) δ S := by
    rw [hAddIdentity_8]
    refine fieldSimpLeAntisymm (D.int v) hm1 ?_
    linarith only [hI.hR v, hAlgebraMapEqEval, hB0, hT, varsX, hSdef]
  have hSBound_5 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hPowLtPowIffRight])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hPowLtPowIffRight])
    linarith only [h3, h4, hSdef]
  obtain ⟨-, hMatrixZModDet, -⟩ := w.logBound_41 hValueNonneg hSBound_5 (hI.hfin v) xEqZero mulRightInProof hRes
  have hK0 : 0 < T / (4 * S) := by positivity
  have hmkImpl := w.cardGtPairNode hI.hω (fun q => w.resMatrix q (D.z v) y S)
    (fun q => (MulNonnegIffOfPosLeftHRTheory.distNonneg_2 w q (hI.hfin v) xEqZero hS0).1) hMatrixZModDet hK0
  have boundedDegree_138 : w.heightImpl (D.z v) + w.heightImpl y + w.algebraMapInProof * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := le_trans (by linarith only [hD1]) w.cardLeAlgebraMap
    exact logLePow_49 (m := (m : ℝ)) hPowLtPowIffRight hSdef hBX isometryInProof_8 hI.hAlgebraMapLeT hAlgebraMapNonneg (hI.hD v)
      (hDy.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) hIndexEqMulLeMulLeft
  have hWithTopIdentity_2 : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hClosedBallMembership.le ?_ 90) hI.hΛ
    nlinarith only [hClosedBallMembership, hk3]
  have hSmoothHypersurfacesEqIdx := mulBoundInProof_255 hPowLtPowIffRight hSdef coefficientNormInProof hCardEqBy_18 (by linarith only [hD1]) hWithTopIdentity_2 boundedDegree_138
  obtain ⟨P, errInProof_14, hRes_6, hColIdentity⟩ :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (hI.hlab v) hmkImpl) (by linarith only [hSmoothHypersurfacesEqIdx, hLe_85])
  have hMemCoeIdentity : P ∈ w.submoduleAddSubmonoid := hI.hω (Finset.mem_coe.2 errInProof_14)
  obtain ⟨E, hE⟩ := hI.submoduleZMod_7 P errInProof_14
  have h7 := ω.naturalInProof P errInProof_14
  have hd := hRes_6 E hE
  have hLeTransIdentity_2 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hNeInProof : ((none, lab) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), lab) := by simp
  have hU : IsUniformLocal fun o i =>
      submoduleZMod_3 E (none, lab) (some (.inr j), lab) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert updateGtIsUnitOneGt hE.1 hNeInProof ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨IsOpenIsConnectedCondition, hLc⟩ : ∃ IsOpenIsConnectedCondition : (w.A.res P).M.F, IsOpenIsConnectedCondition = w.derivationInProof.lNeCard P n b
      (submoduleZMod_3 E (none, lab) (some (.inr j), lab) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have algebraMapInProof_150 : dist (w.polynomialIdentity P (D.z v)) IsOpenIsConnectedCondition ≤ e₁ := by rw [hLc]; exact hd
  have hENNRealGt : ∑ i, Cone.eNNRealLeMetric P n (b i) = rangeIoi_3 n b :=
    (rangeIoiIdentity w.fueterPolyaConjectureStatement b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.realInProof_4 P errInProof_14)⟩)).2
  have hMatrixInr : -rangeIoi_3 n b ≤ conePairing IsOpenIsConnectedCondition (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) := by
    rw [hLc, ← hENNRealGt]; exact coneLeMatrix_9 w.derivationInProof P h7 hI.hb hU evalFinrankIdentity
  have hltImpl : radius IsOpenIsConnectedCondition ≤ matrixInProof_20 * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have hAlgebraMapNeZero : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hprodImpl : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hCardEqBy_31 (hI.hn P errInProof_14) hAlgebraMapNeZero (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt hprodImpl
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.derivationInProof.sqrtBound_2 P h7 hI.hb (ϱ := matrixInProof_20.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.hMatrixBound_2 i 0 μ)) hU
    have hMatrixIdentity_27 : ((matrixInProof_20.toNNReal : ℝ≥0) : ℝ) = matrixInProof_20 := Real.coe_toNNReal _ (by linarith only [hOneLeMatrix])
    rw [hMatrixIdentity_27] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hOneLeMatrix]))
  have hnzImpl : radius (w.polynomialIdentity P (D.z v)) = radius (D.z v) := (w.polynomialIdentityIdentity_4 hMemCoeIdentity (D.z v)).2
  have maxNonnegative_9 : radius (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.polynomialIdentity P (D.z v)) IsOpenIsConnectedCondition 0
    have e1 : radius (w.polynomialIdentity P (D.z v)) = dist (w.polynomialIdentity P (D.z v)) 0 := rfl
    have e2 : radius IsOpenIsConnectedCondition = dist IsOpenIsConnectedCondition 0 := rfl
    have hMatrixBound_2 : matrixInProof_20 ≤ matrixInProof_20 * T := le_mul_of_one_le_right (by linarith only [hOneLeMatrix]) coefficientNormInProof
    linarith only [h1, e1, e2, algebraMapInProof_150, hltImpl, hnzImpl, hI.he₁, hMatrixEqBy_5, hMatrixBound_2, hAlgebraMapEqEval, hB0, hT]
  have hPolynomialIdentityEqRes : w.polynomialIdentity P (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) = evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P) := by
    unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed
    rw [w.polynomialIdentityIdentity_6 hMemCoeIdentity, w.polynomialIdentityEqRes_3 hMemCoeIdentity]
  have hResIdentity_5 : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) = radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
    rw [← hPolynomialIdentityEqRes]; exact (w.polynomialIdentityIdentity_4 hMemCoeIdentity _).2
  have hbdImpl := MulNonnegIffOfPosLeftHRTheory.distNonneg_2 w (w.pairNode P hMemCoeIdentity) (hI.hfin v) xEqZero hS0
  have coeffInProof_53 : dist (D.z v) y ^ 2 ≤ dist (w.polynomialIdentity P (D.z v)) (w.polynomialIdentity P y) ^ 2 +
      8 * S * w.resMatrix (w.pairNode P hMemCoeIdentity) (D.z v) y S := by
    rw [w.polynomialIdentityIffValuation hMemCoeIdentity, w.polynomialIdentityIffValuation hMemCoeIdentity]; exact hbdImpl.2.2
  have hcol : w.resMatrix (w.pairNode P hMemCoeIdentity) (D.z v) y S < T / (4 * S) := hColIdentity hMemCoeIdentity
  have hC : 4 * S * w.resMatrix (w.pairNode P hMemCoeIdentity) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have valuationEqOne_5 := integrableOnEqIoi (D.z v) y
  have toFunInvFun_2 := integrableOnEqIoi (w.polynomialIdentity P (D.z v)) (w.polynomialIdentity P y)
  rw [hnzImpl, (w.polynomialIdentityIdentity_4 hMemCoeIdentity y).2] at toFunInvFun_2
  have hMatrixEqBy_24 : conePairing (w.polynomialIdentity P (D.z v)) (w.polynomialIdentity P y) ≤ conePairing (D.z v) y + T := by
    linarith only [coeffInProof_53, valuationEqOne_5, toFunInvFun_2, hC]
  have hdist : dist y (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, castSuccInProof_5]
  have hdr : dist (w.polynomialIdentity P y) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤ dist y (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
    rw [← hPolynomialIdentityEqRes]; exact w.distBound_24 P _ _
  have hA : radius (D.z v) * dist y (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ≤ 3 / 8 := by
    have := mul_le_mul maxNonnegative_9 hdist dist_nonneg (by linarith only [hClosedBallMembership])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : radius (w.polynomialIdentity P (D.z v)) * dist (w.polynomialIdentity P y) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤ 3 / 8 := by
    rw [hnzImpl]; exact (mul_le_mul_of_nonneg_left hdr (valueNonneg _)).trans hA
  have hAEqLeTrans : radius (D.z v) * dist (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) * dist (w.polynomialIdentity P (D.z v)) IsOpenIsConnectedCondition ≤ e₁ * T := by
    rw [hResIdentity_5, mul_comm]; exact mul_le_mul algebraMapInProof_150 hByIdentity_56 hValueNonnegIdentity_4 hLeTransIdentity_2
  have h2 := matrixLeDist_2 (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) (w.polynomialIdentity P (D.z v)) IsOpenIsConnectedCondition
  rw [matrixIdentity (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) (w.polynomialIdentity P (D.z v)), matrixIdentity (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) IsOpenIsConnectedCondition] at h2
  have h4 := matrixLeDist_2 (w.polynomialIdentity P (D.z v)) (w.polynomialIdentity P y) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P))
  have h5 := matrixLeDist_2 (D.z v) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) y
  have h2' := (abs_le.1 h2).1
  have h4Impl := (abs_le.1 h4).1
  have h5' := (abs_le.1 h5).1
  have hTe : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [hLeTransIdentity_2, coefficientNormInProof]
  linarith only [hMatrixInr, h2', h4Impl, h5', hMatrixEqBy_24, hA', hAEqLeTrans, hB', hTe]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
