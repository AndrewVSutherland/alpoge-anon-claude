module
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.RationalPointApproximation.BoxShearEstimates.PowBound
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

open Classical in
theorem resLeSum (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0)
    (hHn : 1 ≤ Hn) (differentiableOnEqExp : Real.log Hn ≤ S) (hFinrankIdentity : ht p ≤ Real.log Hn) {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, IsRat d (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.EvalGtNcardCondition δ fun P => ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
        (∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
        (BinaryForms.homogeneousCoords s).1 * (p.2 : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * (p.1 : AlgebraicClosureZMod P) → ∀ z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F,
          dist (A.reduceFiltration P w) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
  classical
  have hENNRealGt : totalRank (A.M.Sub Unit) = 1 := subEqOne A
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have mulRingNorm : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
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
  have weierstrassCurve_31 : ∀ v, ∃ w : A.M.F, A.IsFiniteStepGenerated w ∧ StepStepConditionCondition w 1 (R' : ℝ) ∧ d.D w ≤ B v ∧ dist w (y v) ≤ 2 ∧
      |w.firstMoment| ≤ 2 := by
    intro v
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := IsRat.inlBound hA (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨w, h1, h2, h3, by linarith, by linarith⟩
  choose sigmaInProof hRangeEqRangeStep sigmaInProof_7 hDerivativeEqPos sigmaInProof_6 sigmaInProof_8 using weierstrassCurve_31
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (sigmaInProof v) R' := by
    intro v
    obtain ⟨hs, hr⟩ := sigmaInProof_7 v
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hMatrixIdentity_90 : ∀ v, (intMatrixCast ℚ (existsIsUnitFactorial v)).det = 1 := by
    intro v
    have h1 := (Int.castRingHom ℚ).map_det (existsIsUnitFactorial v)
    rw [RingHom.mapMatrix_apply, hdetImpl v] at h1
    simpa [intMatrixCast] using h1.symm
  obtain ⟨E, hEqInProof_43, hDist_3, hMonoIdentity_2, hAlgebraMapMembership, naturalInProof_39⟩ : ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k, (∀ v, E.z v = sigmaInProof v) ∧ E.existsIsUnitFactorial = existsIsUnitFactorial ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = intMatrixCast ℚ (existsIsUnitFactorial v) :=
    ⟨{ g := fun v => intMatrixCast ℚ (existsIsUnitFactorial v)
       det := fun v => by rw [hMatrixIdentity_90 v]; exact one_ne_zero
       pairwise_point_ne := fun v w hvw h => hap hvw (by
         have h2 : ((existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 : ℤ) : ℚ) = 0 := by
           simp only [intMatrixCast, Matrix.map_apply] at h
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
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hByIdentity_73 : E.subalgebraMvPolynomial (atTopElim p) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [atTopElim, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases mulRingNorm ℚ with h | h
      · exact h h0.1
      · exact h h0.2
    · intro h0
      apply hoff v
      have h2 : ((existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [BinaryForms.Data.natDegreeNeEval, naturalInProof_39, intMatrixCast, atTopElim] using h0
      exact_mod_cast h2
  set F := E.ringHomBound (atTopElim p) with hF
  have hVolumeNeTop : A.IsFiniteStepGenerated F := ArithmeticGaussianGeometry.imageSubset E.toData (fun v => by rw [show E.toData.z v = sigmaInProof v from hEqInProof_43 v]; exact hRangeEqRangeStep v) (atTopElim p)
  have hStepConditionEqLift : StepCondition F E.sumR := Lift.leBotIffLtCeil (IsCoprimePadicValIntTheory.onePointInfty E hByIdentity_73)
  have hSigmaIdentity : F.firstMoment = ∑ v, (sigmaInProof v).firstMoment := by
    rw [hF, IsCoprimePadicValIntTheory.sumIdentity_3 E hByIdentity_73]; simp only [hEqInProof_43]
  have hCardLeR : (E.sumR : ℝ) = k * R' := by simp [BinaryForms.Data.sumR, hAlgebraMapMembership]
  have hMulEqBy_10 : |F.firstMoment| ≤ 2 * k := by
    rw [hSigmaIdentity]
    calc |∑ v, (sigmaInProof v).firstMoment| ≤ ∑ v, |(sigmaInProof v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => sigmaInProof_8 v
      _ = 2 * k := by simp [mul_comm]
  have hcomapEq := hA.clsInProof E p hp hByIdentity_73
  have hbal : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [hEqInProof_43 v]; exact hDerivativeEqPos v
  have dirInProof_9 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hDist_2 : (E.sumR : ℝ) ≤ S := by rw [hCardLeR]; linarith
  have hw := IsRat.isMaximalIffAlgebraMap hA hVolumeNeTop hStepConditionEqLift
  have hAddIdentity_175 : (0 : ℝ) ≤ k * (R + 3) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · exact Or.inl (by have := (hy ⟨0, hk⟩).range.sizeLePow hENNRealGt; positivity)
  have hDist_4 : (0 : ℝ) < Hn := by exact_mod_cast hHn
  have hDist : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  have carrierInProof_15 : d.D F ≤ ∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.sumR : ℝ) = 0 := by rw [hCardLeR]; simp
      simp only [h0] at hcomapEq
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hcomapEq ⊢
      linarith
    · have hR0Impl : 0 ≤ R := (hy ⟨0, hk⟩).range.sizeLePow hENNRealGt
      have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hHRIdentity : (2 : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
      have hDistEqBy_2 : (2 : ℝ) ≤ E.sumR := by rw [hCardLeR]; nlinarith only [hk1Impl, hHRIdentity]
      have hLe_69 : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [hk1Impl, hR0Impl]
      have hAddIdentity_42 : (E.sumR : ℝ) ≤ k * (R + 3) := by rw [hCardLeR]; exact aevalCoeff_5
      have hOneBound_59 : (1 : ℝ) ≤ 2 * Hn * (k * (R + 3)) := by
        calc (1 : ℝ) ≤ 2 * 1 * 3 := by norm_num
          _ ≤ 2 * Hn * (k * (R + 3)) := by gcongr
      have hL0Impl : 0 ≤ Real.log (2 * Hn * (k * (R + 3))) := Real.log_nonneg hOneBound_59
      have hLogEqLogNonneg_30 : Real.log Hn ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log hDist_4 (by nlinarith only [hDist, hLe_69])
      have hLogIdentity_204 : Real.log (2 * Hn * E.sumR) ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hsq : (E.sumR : ℝ) ^ 2 ≤ (k * (R + 3)) ^ 2 := pow_le_pow_left₀ dirInProof_9 hAddIdentity_42 2
      have coefficientNormInProof : (E.sumR : ℝ) ^ 2 * ht p ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
        have hDivNonnegIdentity : ht p ≤ Real.log (2 * Hn * (k * (R + 3))) := hFinrankIdentity.trans hLogEqLogNonneg_30
        calc (E.sumR : ℝ) ^ 2 * ht p ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
              mul_le_mul_of_nonneg_left hDivNonnegIdentity (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq hL0Impl
      have h1x : (1 : ℝ) ≤ 2 * Hn * E.sumR := by
        calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
          _ ≤ 2 * Hn * E.sumR := by gcongr
      have hT2Impl : (E.sumR : ℝ) ^ 2 * Real.log (2 * Hn * E.sumR) ≤
          (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
        mul_le_mul hsq hLogIdentity_204 (Real.log_nonneg h1x) (sq_nonneg _)
      have hLinearCombinationIdentity_3 : 0 ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by positivity
      rw [hMonoIdentity_2] at hcomapEq
      linarith only [hcomapEq, hbal, coefficientNormInProof, hT2Impl, hLinearCombinationIdentity_3]
  refine ⟨F.shiftByNegFirstMoment, hw.mono (by rw [hCardLeR]; linarith) carrierInProof_15, ?_⟩
  obtain ⟨evalInProof_2, hEvalGoodReduction, hEvalGoodReduction_3, hEvalGoodReduction_2⟩ := hA.goodReduction E
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.sumR * (∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) with hX
  have hBallMembership_5 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have differentiableOnEqExp : Real.log (2 * E.H * E.sumR) ≤ 3 * S := by
      rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.sumR) = Real.log 2 + Real.log E.H + Real.log E.sumR := by
          have hH0 : (0 : ℝ) < E.H := by rw [hMonoIdentity_2]; exact hDist_4
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) hH0.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.sumR ≤ E.sumR - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [hMonoIdentity_2]; exact differentiableOnEqExp
        linarith
    have hLogNonneg : 0 ≤ Real.log (2 * E.H * E.sumR) := by
      rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.sumR := by
          have : 0 < E.sumR := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [hMonoIdentity_2]; exact hDist
        nlinarith
    have hinImpl : ∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.sumR : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ dirInProof_9 hDist_2 2
      have h2 : (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 differentiableOnEqExp hLogNonneg (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [hbal, hB, h2, h3]
    have hLogEqAddNonneg : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.sumR * (∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := rfl
      _ ≤ 2 * E.sumR * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left hinImpl (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.sumR * evalInProof_2 P / δ ^ 2
  have rEqZero : ∀ P, 0 ≤ f P := fun P => by have := hEvalGoodReduction P; positivity
  have hSupportIdentity : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.sumR * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.sumR / δ ^ 2 * ∑ P ∈ ω.S, evalInProof_2 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.sumR / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hEvalGoodReduction_3 ω.S) (by positivity)
      _ = 16 * E.sumR * X / δ ^ 2 := by ring
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω f rEqZero (K := 1) one_pos hSupportIdentity)
    (powBoundInProof_223 hS hδ dirInProof_9 hDist_2 hBallMembership_5 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs hslImpl z
  have hCore : 4 * (E.sumR : ℝ) * evalInProof_2 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.sumR : ℝ) * evalInProof_2 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have mulLeAdd : ∀ v, ((existsIsUnitFactorial v 0 0 : ℤ) : AlgebraicClosureZMod P) ≠ 0 ∨ ((existsIsUnitFactorial v 0 1 : ℤ) : AlgebraicClosureZMod P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : AlgebraicClosureZMod P)) ((Matrix.det_fin_two (existsIsUnitFactorial v)).symm.trans (hdetImpl v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := cNeSupportMonomial (mulRingNorm (AlgebraicClosureZMod P)) hslImpl
  have hMvPolynomialDistinct_2 : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, xEqY_9 (mulLeAdd v) (hnd v) ?_⟩
    rw [hcs]
    simp only [mvPolynomialInProof_32, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have hPairwiseEqBy : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 : ℤ) : AlgebraicClosureZMod P) = 0 :=
      (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) P _).2 hdvd
    push_cast at hm
    apply xEqY_9 (mulLeAdd v) (hnd v)
    have hw := hnd w
    simp only [mvPolynomialInProof_32] at hw
    rcases mulLeAdd w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((existsIsUnitFactorial v 0 0 : ℤ) : AlgebraicClosureZMod P) * hw - (BinaryForms.homogeneousCoords (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (BinaryForms.homogeneousCoords (nd w)).1 * hm + ((existsIsUnitFactorial v 0 1 : ℤ) : AlgebraicClosureZMod P) * hw
  obtain ⟨E', hEImpl⟩ := E.existsResInt P (by rw [hDist_3]; exact hPairwiseEqBy)
  have hByIdentity_15 : E'.subalgebraMvPolynomial ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases mulRingNorm (AlgebraicClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := hMvPolynomialDistinct_2 v
      simpa [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, hDist_3, intMatrixCast, mvPolynomialInProof_32] using this
  have hDistBound_11 : dist (A.reduceFiltration P F) (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) < δ / 2 := by
    have h := (hEvalGoodReduction_2 P E' hEImpl).2 p hByIdentity_15
    have h0 := dist_nonneg (x := A.reduceFiltration P F) (y := E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)))
    nlinarith only [h, h0, hCore, hValueNonneg]
  let z' : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.reduceFiltration P (sigmaInProof h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.reduceFiltration P (sigmaInProof v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have hHImpl : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    rw [singleLeSumZeroLeEq (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, supportMonomialEq E' _ hc0, supportMonomialEq_3 E' hByIdentity_15]
    · have := hnd v
      simpa [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, hDist_3, intMatrixCast, mvPolynomialInProof_32] using this
    · rw [hEImpl.2.1 v, hz' v, hEqInProof_43 v]
  have hResEqMatrixIdentity : totalRank ((A.res P).M.Sub Unit) = 1 := MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 (A.res P)
  have hGH : dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (A.reduceFiltration P (y v)) (z (nd v)) + 2) := by
    calc dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hHImpl]; exact hDistBound_11.le
          · exact distBound_8 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.reduceFiltration P (sigmaInProof v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
      _ ≤ δ / 2 + ∑ v, (dist (A.reduceFiltration P (y v)) (z (nd v)) + 2) := by
          gcongr with v
          calc dist (A.reduceFiltration P (sigmaInProof v)) (z (nd v))
              ≤ dist (A.reduceFiltration P (sigmaInProof v)) (A.reduceFiltration P (y v)) + dist (A.reduceFiltration P (y v)) (z (nd v)) :=
                dist_triangle _ _ _
            _ ≤ 2 + dist (A.reduceFiltration P (y v)) (z (nd v)) := by
                gcongr
                exact (distBound_3 P _ _).trans (sigmaInProof_6 v)
            _ = dist (A.reduceFiltration P (y v)) (z (nd v)) + 2 := by ring
  have hUnivEqSum : (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment = ∑ v, (z (nd v)).firstMoment := by
    rw [sumIdentity_12 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have hctr : dist (A.reduceFiltration P F).shiftByNegFirstMoment (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment| := by
    set G := A.reduceFiltration P F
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
  calc dist (A.reduceFiltration P F.shiftByNegFirstMoment) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.reduceFiltration P F).shiftByNegFirstMoment (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.resIdentity_6]
    _ ≤ dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment| := hctr
    _ ≤ δ / 2 + ∑ v, (dist (A.reduceFiltration P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).firstMoment| := by
        rw [hUnivEqSum] at *
        linarith
    _ ≤ ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).firstMoment| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end ZeroFreeHalfPlane
