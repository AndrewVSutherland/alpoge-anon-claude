module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.RationalPointApproximation.BoxShearEstimates.PowBound2
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.BoxShearEstimates.PowBound
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.ResidueGeometry.UnipotentAveraging.DistBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GoodReductionSumAttachTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem existsIsRatAlgebraMap (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.subalgebraInProof ω)
    (hc : w.algebraMapInProof ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * (p.1 : 𝓞 L) + existsIsUnitFactorial v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (hHn : 1 ≤ Hn) (differentiableOnEqExp : Real.log Hn ≤ S) (hFinrankIdentity : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.algebraMapInProof * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.EvalGtNcardCondition δ fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
        (∀ v, w.ι P hP (existsIsUnitFactorial v 0 0) * (BinaryForms.homogeneousCoords (nd v)).1 + w.ι P hP (existsIsUnitFactorial v 0 1) * (BinaryForms.homogeneousCoords (nd v)).2 = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
        (BinaryForms.homogeneousCoords s).1 * (p.2 : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * (p.1 : AlgebraicClosureZMod P) → ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
          dist (w.polynomialIdentity P x) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
  classical
  have hENNRealGt : totalRank (w.W.M.Sub Unit) = 1 := MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 w.W
  have hAlgebraMapNonneg : (0 : ℝ) ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have mulRingNorm : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have aevalCoeff_5 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have hR0Impl : 0 ≤ R := (hy ⟨0, hk⟩).range.sizeLePow hENNRealGt
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one hR0Impl
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have weierstrassCurve_31 : ∀ v, ∃ u : w.W.M.F, w.RangeStepCondition u ∧ StepStepConditionCondition u 1 (R' : ℝ) ∧ w.heightImpl u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.firstMoment| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.inlBound (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose sigmaInProof hRangeEqRangeStep sigmaInProof_7 hDerivativeEqPos sigmaInProof_6 sigmaInProof_8 using weierstrassCurve_31
  have hSupportMonomialEqBy_2 : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (u : M.F), StepStepConditionCondition u 1 (R' : ℝ) → BinaryForms.IsIntegerStepWithin u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (sigmaInProof v) R' := fun v => hSupportMonomialEqBy_2 _ (sigmaInProof_7 v)
  have hMatrixIdentity_5 : ∀ v, (toF (𝔽 := L) (existsIsUnitFactorial v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (existsIsUnitFactorial v)
    rw [RingHom.mapMatrix_apply, hdetImpl v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, hEqInProof_43, hDist_3, hMonoIdentity_2, hAlgebraMapMembership, naturalInProof_39⟩ : ∃ E : w.SupportMonomialDataMatrixExtData k, (∀ v, E.z v = sigmaInProof v) ∧ E.existsIsUnitFactorial = existsIsUnitFactorial ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (existsIsUnitFactorial v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (existsIsUnitFactorial v)
       det := fun v => by rw [hMatrixIdentity_5 v]; exact one_ne_zero
       pairwise_point_ne := fun v v' hvw h => hap hvw (by
         have h2 : (((existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := sigmaInProof
       R := fun _ => R'
       int := hint
       existsIsUnitFactorial := existsIsUnitFactorial
       cast := fun _ => rfl
       one := hdetImpl
       fin := hRangeEqRangeStep
       H := Hn
       one_le := hHn
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := ((p.1 : L), (p.2 : L)) with hq
  have hq0Impl : q ≠ 0 := by
    intro h0
    simp only [hq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    rcases mulRingNorm L with h | h
    · exact h h0.1
    · exact h h0.2
  have hPowIdentity_51 : E.subalgebraMvPolynomial q := by
    refine ⟨hq0Impl, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((existsIsUnitFactorial v 0 0 * (p.1 : 𝓞 L) + existsIsUnitFactorial v 0 1 * (p.2 : 𝓞 L) : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [BinaryForms.Data.natDegreeNeEval, naturalInProof_39, toF, hq] using h0
    exact_mod_cast h2
  obtain ⟨hVolumeNeTop, hcomapEq⟩ := (w.algebraMapInProof_5.multiplicityLeMul E).2 p hp hPowIdentity_51
  set F := E.ringHomBound q with hF
  have hAttach : E.saturatedFiltration.fiber q = F := supportMonomialEq_3 E.toData hPowIdentity_51
  have hStepConditionEqLift : StepCondition F E.sumR := by
    rw [← hAttach]; exact leBotIffLtCeil (BinaryForms.Data.onePointInfty E.toData hq0Impl)
  have hSigmaIdentity : F.firstMoment = ∑ v, (sigmaInProof v).firstMoment := by
    rw [← hAttach, BinaryForms.Data.sumIdentity_3 E.toData hq0Impl]; simp only [hEqInProof_43]
  have hCardLeR : (E.sumR : ℝ) = k * R' := by simp [BinaryForms.Data.sumR, hAlgebraMapMembership]
  have hMulEqBy_10 : |F.firstMoment| ≤ 2 * k := by
    rw [hSigmaIdentity]
    calc |∑ v, (sigmaInProof v).firstMoment| ≤ ∑ v, |(sigmaInProof v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => sigmaInProof_8 v
      _ = 2 * k := by simp [mul_comm]
  have hbal : ∑ v, w.heightImpl (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [hEqInProof_43 v]; exact hDerivativeEqPos v
  have dirInProof_9 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hDist_2 : (E.sumR : ℝ) ≤ S := by rw [hCardLeR]; linarith
  have hw := Ext.IsRat.isMaximalIffAlgebraMap hVolumeNeTop hStepConditionEqLift
  have hDist : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  have carrierInProof_15 : w.heightImpl F ≤
      ∑ v, B v + 4 * w.algebraMapInProof * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rw [hMonoIdentity_2] at hcomapEq
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.sumR : ℝ) = 0 := by rw [hCardLeR]; simp
      rw [h0] at hcomapEq
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add] at hcomapEq ⊢
      linarith
    · have hR0Impl : 0 ≤ R := (hy ⟨0, hk⟩).range.sizeLePow hENNRealGt
      have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hLe_69 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [hk1Impl, hR0Impl]
      have hAddIdentity_42 : (E.sumR : ℝ) ≤ k * (R + 3) := by rw [hCardLeR]; exact aevalCoeff_5
      have hDivNonnegIdentity : 0 ≤ ht p := by unfold ht; exact Real.log_natCast_nonneg _
      have hT := logBound_203 hAlgebraMapNonneg dirInProof_9 hAddIdentity_42 hLe_69 hDist hDivNonnegIdentity hFinrankIdentity
      linarith only [hcomapEq, hbal, hT]
  refine ⟨F.shiftByNegFirstMoment, Ext.IsRat.mono hw (by rw [hCardLeR]; linarith) carrierInProof_15, ?_⟩
  obtain ⟨evalInProof_2, hEvalGoodReduction, hEvalGoodReduction_3, hEvalGoodReduction_2⟩ := w.algebraMapInProof_5.goodReduction E
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.sumR * (∑ v, w.heightImpl (E.z v) + w.algebraMapInProof * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) with hX
  set ddImpl : ℝ := (Fintype.card w.D : ℝ) with hdd
  have hPowerSeriesIdentity_4 : 0 < ddImpl := by
    haveI := w.ω.index_nonempty
    rw [hdd]; exact_mod_cast Fintype.card_pos
  have hLeTransIdentity_81 : ddImpl ≤ S := le_trans w.algebraMapInProof_5.finrankPos hc
  have hBallMembership_5 : ddImpl * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.sumR : ℝ) = 0 ∨ 1 ≤ (E.sumR : ℝ) := by
      rcases Nat.eq_zero_or_pos E.sumR with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have expInProof_149 : (1 : ℝ) ≤ E.H := by rw [hMonoIdentity_2]; exact hDist
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [hMonoIdentity_2]; exact differentiableOnEqExp
    exact finsuppBound hS hc hPowerSeriesIdentity_4.le hLeTransIdentity_81 dirInProof_9 hr1 hDist_2 (hbal.trans hB) expInProof_149 hlH
  let f : valuationSubringInProof L → ℝ := fun r => 16 * E.sumR * evalInProof_2 r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.submoduleAddSubmonoid then f (w.pairNode P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := hEvalGoodReduction (w.pairNode P ‹_›); positivity
    · exact le_rfl
  have hLogEqBy_10 : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.sumR * (ddImpl * X) / δ ^ 2 := by
    let pa : ω.S → valuationSubringInProof L := fun P => w.pairNode P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = ddImpl * (f (pa P) * w.logCard (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 P.2)
      have hwt : w.logCard (pa P) = Real.log (P.1 : ℕ) / ddImpl := rfl
      have hgPImpl : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, hgPImpl, mul_comm ddImpl, mul_assoc, div_mul_cancel₀ _ hPowerSeriesIdentity_4.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, ddImpl * (f (pa P) * w.logCard (pa P)) := Finset.sum_congr rfl key
      _ = ddImpl * ∑ r ∈ ω.S.attach.image pa, f r * w.logCard r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = ddImpl * (16 * E.sumR / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, evalInProof_2 r * w.logCard r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ ddImpl * (16 * E.sumR / δ ^ 2 * X) := by
          gcongr
          exact hEvalGoodReduction_3 _
      _ = 16 * E.sumR * (ddImpl * X) / δ ^ 2 := by ring
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω g hg0 (K := 1) one_pos hLogEqBy_10)
    (powBoundInProof_306 hS hδ dirInProof_9 hDist_2 hBallMembership_5 hΛ) ?_
  intro P _ hgPImpl hP nd hinj hnd s hs hslImpl z
  set pr := w.pairNode P hP
  have hfP : 16 * (E.sumR : ℝ) * evalInProof_2 pr / δ ^ 2 < 1 := by
    have := hgPImpl
    simp only [g, dif_pos hP] at this
    exact this
  have hCore : 4 * (E.sumR : ℝ) * evalInProof_2 pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.sumR : ℝ) * evalInProof_2 pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have hred : ∀ u : w.W.M.F, w.polynomialIdentity P u = w.resInProof pr u := fun u => by
    unfold PairMemDomUpperData.polynomialIdentity; rw [dif_pos hP]; rfl
  have mulLeAdd : ∀ v, w.ι P hP (existsIsUnitFactorial v 0 0) ≠ 0 ∨ w.ι P hP (existsIsUnitFactorial v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (existsIsUnitFactorial v)).symm.trans (hdetImpl v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := cNeSupportMonomial (mulRingNorm (AlgebraicClosureZMod P)) hslImpl
  have hMvPolynomialDistinct_2 : ∀ v, w.ι P hP (existsIsUnitFactorial v 0 0) * (p.1 : AlgebraicClosureZMod P) + w.ι P hP (existsIsUnitFactorial v 0 1) * (p.2 : AlgebraicClosureZMod P) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, xEqY_9 (mulLeAdd v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have hPairwiseEqBy : Pairwise fun v v' => w.ι P hP (existsIsUnitFactorial v 0 0) * w.ι P hP (existsIsUnitFactorial v' 0 1) ≠
      w.ι P hP (existsIsUnitFactorial v 0 1) * w.ι P hP (existsIsUnitFactorial v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply xEqY_9 (mulLeAdd v) (hnd v)
    have hw := hnd v'
    rcases mulLeAdd v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (existsIsUnitFactorial v 0 0) * hw - (BinaryForms.homogeneousCoords (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (BinaryForms.homogeneousCoords (nd v')).1 * hm + w.ι P hP (existsIsUnitFactorial v 0 1) * hw
  have hdetP : ∀ v, ((existsIsUnitFactorial v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (existsIsUnitFactorial v)
    rw [RingHom.mapMatrix_apply, hdetImpl v, map_one] at h1
    exact h1.symm
  let E' : BinaryForms.Data (w.A.res P).M k :=
    { g := fun v => (existsIsUnitFactorial v).map (w.ι P hP)
      det := fun v => by rw [hdetP v]; exact one_ne_zero
      pairwise_point_ne := hPairwiseEqBy
      z := fun v => w.resInProof pr (sigmaInProof v)
      R := fun _ => R'
      int := fun v => hSupportMonomialEqBy_2 _ ((SubmoduleMaskElimMaskData.stepConditionRes w.toSubmoduleMaskElimMaskData pr).2 (sigmaInProof_7 v)) }
  have hEImpl : E.ResCondition pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (existsIsUnitFactorial v).map (w.ι P hP) = (E.existsIsUnitFactorial v).map (w.ι P hP)
      rw [hDist_3]
    · show w.resInProof pr (sigmaInProof v) = w.resInProof pr (E.z v)
      rw [hEqInProof_43 v]
    · funext v
      exact (hAlgebraMapMembership v).symm
  have hByIdentity_15 : E'.subalgebraMvPolynomial ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases mulRingNorm (AlgebraicClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · exact hMvPolynomialDistinct_2 v
  have hByIdentity_106 : E'.subalgebraMvPolynomial (pr.1.ι (p.1 : 𝓞 L), pr.1.ι (p.2 : 𝓞 L)) := by
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : AlgebraicClosureZMod P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : AlgebraicClosureZMod P) := map_intCast _ _
    rw [e1, e2]; exact hByIdentity_15
  have hDistBound_11 : dist (w.resInProof pr F) (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) < δ / 2 := by
    have h := (hEvalGoodReduction_2 pr E' hEImpl).2 ((p.1 : 𝓞 L), (p.2 : 𝓞 L)) hByIdentity_106
    have e1 : pr.1.ι (p.1 : 𝓞 L) = (p.1 : AlgebraicClosureZMod P) := map_intCast _ _
    have e2 : pr.1.ι (p.2 : 𝓞 L) = (p.2 : AlgebraicClosureZMod P) := map_intCast _ _
    have e3Impl : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := by push_cast; rfl
    have e4 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := by push_cast; rfl
    have h' : dist (w.resInProof pr F) (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) ^ 2 ≤ 4 * E.sumR * evalInProof_2 pr := by
      rw [hF, hq, ← e1, ← e2, ← e3Impl, ← e4]; exact h
    have h0 := dist_nonneg (x := w.resInProof pr F) (y := E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)))
    nlinarith only [h', h0, hCore, hValueNonneg]
  let z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.resInProof pr (sigmaInProof h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.polynomialIdentity P (sigmaInProof v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.resInProof pr (sigmaInProof h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, hred]
  have hHImpl : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    rw [singleLeSumZeroLeEq (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, supportMonomialEq E' _ hc0, supportMonomialEq_3 E' hByIdentity_15]
    · exact hnd v
    · exact ((hz' v).trans (hred _)).symm
  have hResEqMatrixIdentity : totalRank ((w.A.res P).M.Sub Unit) = 1 := MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 (w.A.res P)
  have hGH : dist (w.polynomialIdentity P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2) := by
    calc dist (w.polynomialIdentity P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.polynomialIdentity P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hHImpl, hred]; exact hDistBound_11.le
          · exact distBound_8 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.polynomialIdentity P (sigmaInProof v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.polynomialIdentity P (sigmaInProof v)) (w.polynomialIdentity P (y v)) ≤ 2 := by
            rw [hred, hred]; exact (SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData pr _ _).trans (sigmaInProof_6 v)
          have h2 := dist_triangle (w.polynomialIdentity P (sigmaInProof v)) (w.polynomialIdentity P (y v)) (z (nd v))
          linarith
  have hUnivEqSum : (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment = ∑ v, (z (nd v)).firstMoment := by
    rw [sumIdentity_12 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have hctr : dist (w.polynomialIdentity P F).shiftByNegFirstMoment (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.polynomialIdentity P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment| := by
    set G := w.polynomialIdentity P F
    set H := frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s
    have h1 := L2Filtration.distIdentity_12 hResEqMatrixIdentity G.shiftByNegFirstMoment H
    rw [L2Filtration.midEq hResEqMatrixIdentity, L2Filtration.valueEqZero_13 hResEqMatrixIdentity] at h1
    have h2 := L2Filtration.distBound_2 hResEqMatrixIdentity G H
    have h3 := dist_nonneg (x := G.shiftByNegFirstMoment) (y := H.shiftByNegFirstMoment)
    have h4 := dist_nonneg (x := G.shiftByNegFirstMoment) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have h6Impl := abs_nonneg H.firstMoment
    have h7 := sq_abs H.firstMoment
    have hb2 : dist G.shiftByNegFirstMoment H.shiftByNegFirstMoment ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have ha2Impl : dist G.shiftByNegFirstMoment H ^ 2 ≤ (dist G H + |H.firstMoment|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, h6Impl]
    nlinarith only [ha2Impl, h4, h5, h6Impl]
  have hPolynomialIdentityIdentity_3 : w.polynomialIdentity P F.shiftByNegFirstMoment = (w.polynomialIdentity P F).shiftByNegFirstMoment := by
    rw [hred, hred]; exact DepSubalgebraEndDegreeDepData.resIdentity_6 (Z := w.res pr) (y := F)
  calc dist (w.polynomialIdentity P F.shiftByNegFirstMoment) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.polynomialIdentity P F).shiftByNegFirstMoment (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) := by rw [hPolynomialIdentityIdentity_3]
    _ ≤ dist (w.polynomialIdentity P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment| := hctr
    _ ≤ δ / 2 + ∑ v, (dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).firstMoment| := by
        rw [hUnivEqSum] at *
        linarith
    _ ≤ ∑ v, dist (w.polynomialIdentity P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GoodReductionSumAttachTheory
