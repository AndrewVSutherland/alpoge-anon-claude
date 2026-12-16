module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ScaleParameters.Mono
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem suppLogEqHeight (ν : h.CharZeroInjectiveCondition) (y : h.W.M.F) : h.suppLog ν y = h.heightImpl y - boundedDegreeMembership ν y := rfl

theorem heightIdentity_6 (y : h.W.M.F) : h.heightImpl y.shiftByNegFirstMoment = h.heightImpl y := by
  have e := h.heightIdentity_4 1 (-y.firstMoment) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [L2Filtration.shiftByNegFirstMoment]
  exact e

private theorem subEqOne_5 : totalRank (h.W.M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.matrixEqRange]
  exact h.W.mass

private theorem valueNonneg_267 (p : valuationSubringInProof L) : 0 ≤ h.logCard p := by
  unfold Ext.logCard
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem unfoldSumCongrEq_3 (ν : h.CharZeroInjectiveCondition) (y : h.W.M.F) : boundedDegreeMembership ν y.shiftByNegFirstMoment = boundedDegreeMembership ν y := by
  unfold boundedDegreeMembership
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.surjectiveIffValuation p).natAbsEqMul 1 (-y.firstMoment) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [L2Filtration.shiftByNegFirstMoment, e]

variable (h) in
theorem suppLogIdentity_2 (ν : h.CharZeroInjectiveCondition) (y : h.W.M.F) : h.suppLog ν y.shiftByNegFirstMoment = h.suppLog ν y := by
  rw [suppLogEqHeight, suppLogEqHeight, heightIdentity_6, unfoldSumCongrEq_3]

theorem valueNonneg_25 (ν : h.CharZeroInjectiveCondition) : 0 ≤ h.suppLog_2 ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (valueNonneg_267 h p) dist_nonneg

theorem distUnfold (ν : h.CharZeroInjectiveCondition) (y y' : h.W.M.F) :
    |boundedDegreeMembership ν y - boundedDegreeMembership ν y'| ≤ dist y y' * h.suppLog_2 ν := by
  unfold boundedDegreeMembership SubmoduleMaskElimMaskData.suppLog_2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.logCard p := valueNonneg_267 h p
  have key := ((h.surjectiveIffValuation p).integralIdentityIdentity y y').2.2.2.2 (ν.n p) L2Point.o (ν.integralIdentity p) (h.surjectiveIffValuation p).integralIdentityEqZero
  simp only [(h.surjectiveIffValuation p).valueEqZero_16, sub_zero] at key
  have hc : dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ≤ dist y y' := L2Filtration.distBound_2 (subEqOne_5 h) y y'
  calc |h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p) - h.logCard p * (h.surjectiveIffValuation p).b y' (ν.n p)|
      = h.logCard p * |(h.surjectiveIffValuation p).b y (ν.n p) - (h.surjectiveIffValuation p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.logCard p * (dist y y' * dist (ν.n p) L2Point.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.logCard p * dist (ν.n p) L2Point.o) := by ring

theorem distIdentity_34 (y : h.W.M.F) : dist y.shiftByNegFirstMoment y = |y.firstMoment| := by
  rw [dist_comm]
  exact Ultralimits.TransIsBigOCeilLtAddOneTheory.distIdentity_7 (subEqOne_5 h) y

theorem spanEqZero_2 {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (boxSum s p).firstMoment = ∑ i ∈ s, (p i).firstMoment := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem boundedDegreeMvPolynomial_7 (p : valuationSubringInProof L) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) : (h.surjectiveIffValuation p).b 0 n = 0 := by
  have e := (h.surjectiveIffValuation p).natAbsEqMul 0 0 (0 : h.W.M.F) n
  rw [RadialMetricAction.valueEqZero_10, L2Filtration.natAbsEqX, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem suppLogEqZero (ν : h.CharZeroInjectiveCondition) : h.suppLog ν 0 = 0 := by
  rw [suppLogEqHeight, h.valueEqZero_65]
  simp [boundedDegreeMembership, boundedDegreeMvPolynomial_7]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem heightLeDist_2 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.RangeStepCondition q ∧ StepLogCondition q δ (R + 2) ∧ w.heightImpl q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.firstMoment| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, spanUniv_33⟩ := hy.inlBound hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], spanUniv_33⟩

theorem foldrLeSuppLog {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.RangeStepCondition q ∧ StepLogCondition q δ (R + 2)) →
      w.RangeStepCondition (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → StepLogCondition (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.CharZeroInjectiveCondition, w.suppLog ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.suppLog ν)).sum + l.length * (w.algebraMapInProof * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.aevalIff.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [suppLogEqZero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have frameInProof_2 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
    have hK : 0 ≤ w.algebraMapInProof * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, boxEqTop, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have hAddEqBy_6 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.piFiniteIccLe hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := StepLogCondition.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.algebraMapInProof_5.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (StepLogCondition.mono' hx.2 frameInProof_2)
          (StepLogCondition.mono' hm hAddEqBy_6) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
