module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

section Arith
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem suppLogEqHeight (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (y : A.M.F) : d.suppLog ν y = d.D y - boundedDegreeMembership ν y := rfl

theorem heightIdentity_6 (y : A.M.F) : d.D y.shiftByNegFirstMoment = d.D y := by
  have h := d.natAbsEqMul_2 1 (-y.firstMoment) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [L2Filtration.shiftByNegFirstMoment]
  exact h

theorem unfoldSumCongrEq_3 (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (y : A.M.F) : boundedDegreeMembership ν y.shiftByNegFirstMoment = boundedDegreeMembership ν y := by
  unfold boundedDegreeMembership
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).natAbsEqMul 1 (-y.firstMoment) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [L2Filtration.shiftByNegFirstMoment, h]

theorem suppLogIdentity_2 (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (y : A.M.F) : d.suppLog ν y.shiftByNegFirstMoment = d.suppLog ν y := by
  rw [suppLogEqHeight, suppLogEqHeight, heightIdentity_6, unfoldSumCongrEq_3]

theorem valueNonneg_25 (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) : 0 ≤ suppLog_2 ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem distUnfold (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) (y y' : A.M.F) :
    |boundedDegreeMembership ν y - boundedDegreeMembership ν y'| ≤ dist y y' * suppLog_2 ν := by
  unfold boundedDegreeMembership suppLog_2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have differentiableOnEqExp : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).integralIdentityIdentity y y').2.2.2.2 (ν.n ℓ) L2Point.o (ν.integralIdentity ℓ) (A.pl ℓ).integralIdentityEqZero
  simp only [(A.pl ℓ).valueEqZero_16, sub_zero] at key
  have hc : dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ≤ dist y y' := L2Filtration.distBound_2 (subEqOne A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg differentiableOnEqExp]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) L2Point.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) differentiableOnEqExp
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) L2Point.o) := by ring

theorem distIdentity_34 (y : A.M.F) : dist y.shiftByNegFirstMoment y = |y.firstMoment| := by
  rw [dist_comm]
  exact Ultralimits.TransIsBigOCeilLtAddOneTheory.distIdentity_7 (subEqOne A) y

theorem valueEqZero_302 (y : A.M.F) : y.shiftByNegFirstMoment.firstMoment = 0 := L2Filtration.valueEqZero_13 (subEqOne A) y

theorem spanEqZero_2 {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (boxSum s p).firstMoment = ∑ i ∈ s, (p i).firstMoment := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem boundedDegreeMvPolynomial_7 (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).natAbsEqMul 0 0 (0 : A.M.F) n
  rw [RadialMetricAction.valueEqZero_10, L2Filtration.natAbsEqX, NNReal.coe_zero, zero_mul] at h
  exact h

theorem suppLogEqZero (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) : d.suppLog ν 0 = 0 := by
  rw [suppLogEqHeight, d.depEqOne]
  simp [boundedDegreeMembership, boundedDegreeMvPolynomial_7]

end Arith

theorem StepLogCondition.mono' {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {δ R R' : ℝ} (h : StepLogCondition y δ R) (hR : R ≤ R') :
    StepLogCondition y δ R' := by
  have h' : StepCondition y R' := StepCondition.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : PairMemDomUpperData)

theorem heightLeDist_2 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.IsFiniteStepGenerated q ∧ StepLogCondition q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.firstMoment| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, spanUniv_33⟩ := hy.inlBound w.bGt hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], spanUniv_33⟩

theorem foldrLeSuppLog {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.IsFiniteStepGenerated q ∧ StepLogCondition q δ (R + 2)) →
      w.A.IsFiniteStepGenerated (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → StepLogCondition (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A, w.d.suppLog ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.suppLog ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, fun h => absurd rfl h, fun ν => ?_⟩
    simp [suppLogEqZero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have frameInProof_2 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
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
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := StepLogCondition.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.logBound_30 ν w.bGt.box hδ (by linarith) hx.1 hl.1 (StepLogCondition.mono' hx.2 frameInProof_2) (StepLogCondition.mono' hm hAddEqBy_6)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end ZeroFreeHalfPlane
