import P.DiophantineApplications.CurveFunctionFields.JumpBaseBound
import P.DiophantineApplications.CurveDerivativeSizes.Integral
import P.DiophantineApplications.RationalDistanceSets.EncardENat2

namespace Arithmetic.CurveBounds
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Corollaries Corollaries.Curves Corollaries.ModelValuationSubringFieldAdjoinData Polynomial

def strongBound (g : ℕ) : ℕ := ack 18 (g + 5)

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

theorem strongBoundEqAck : strongBound = fun g => ack 18 (g + 5) := Eq.refl strongBound

theorem degreeBoundEqJump_2 : degreeBound = jump^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl degreeBound

theorem computableStrongBound : Computable strongBound := ComputableAckLeAckTheory.computableInProof_53 strongBoundEqAck

theorem zEqPow_4 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computableInProof_124 {G B : ℕ → ℕ} (hB : B = jump^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact computableConst _ ih

theorem degreeBoundEqJump : degreeBound = jump^[7] finrankBound_6 :=
  zEqPow_4 jump degreeBoundEqJump_2 ComputableAckLeAckTheory.finrankBoundEqJump

theorem computableDegreeBound : Computable degreeBound :=
  computableInProof_124 degreeBoundEqJump (computableFinrankBound computableConst)

theorem jumpArithmeticStrongBound : ClosedConditionDimCondition 5 jumpArithmetic_2 strongBound :=
  ComputableAckLeAckTheory.jumpArithmetic_3 strongBoundEqAck (by norm_num)

theorem curvesIntegral {G B : ℕ → ℕ} (h : ClosedConditionDimCondition 5 G B) (fibre : CorollariesCondition_4 G) : NumberFieldGenusCondition_4 B :=
  (Curves.integralInProof_6 _ _ h).1 fibre

theorem strongBoundInProof_2 : NumberFieldGenusCondition_4 strongBound := curvesIntegral jumpArithmeticStrongBound jumpArithmetic

structure DegreeIntegralIntegralData (B : ℕ → ℕ) : Prop where
  degree : NumberFieldGenusCondition_2 B
  finsuppEqAdd : NumberFieldGenusCondition B
  integralInProof_7 : Integral.NumberFieldEncardCondition_2 B
  line : IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (B 0)
  general : IsSquareCosphericalTheory.RationalDistanceGeneralPosition (B 0)
  line_or_circle : RationalDistanceSets.RationalDistanceLineOrCircle (B 0)

theorem framesAll {G B : ℕ → ℕ} (hB : B = jump^[7] G) (h : ValuationCondition G) (all : ArithmeticCondition_20 G) : DegreeIntegralIntegralData B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → ClosedConditionDimCondition k (jump^[i] G) (jump^[n] G) := fun i k n hn => ⟨h.valuationConditionEffectiveForm i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.jumpLeRoot (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → CorollariesCondition_5 (jump^[n] G) := fun n hn =>
    (aevalElimGt (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves.integralInProof_6 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have hComputableGt_3 := (Curves.integralInProof_6 _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have hIntegralIdentity_2 := RationalDistanceSets.integralInProof_19 _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨hComputableGt_3.1, hComputableGt_3.2, (ComputableAckLeAckTheory.integralInProof_6 _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, hIntegralIdentity_2.1, hIntegralIdentity_2.2,
    RationalDistanceSets.encardENat_2 (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem elimInProof_3 : DegreeIntegralIntegralData degreeBound :=
  framesAll degreeBoundEqJump ComputableAckLeAckTheory.valuationConditionFinrankBound jumpInProof_45.arithmeticFinrankBound

theorem ackGt_7 : NumberFieldGenusCondition_2 degreeBound := elimInProof_3.degree

theorem ackGt_24 : NumberFieldGenusCondition degreeBound := elimInProof_3.finsuppEqAdd

theorem integralGtAck_2 : Integral.NumberFieldEncardCondition_2 degreeBound := elimInProof_3.integralInProof_7

theorem rationalDistance_nearLineOrCircle : IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (degreeBound 0) := elimInProof_3.line

theorem rationalDistance_generalPosition : IsSquareCosphericalTheory.RationalDistanceGeneralPosition (degreeBound 0) := elimInProof_3.general

theorem rationalDistance_lineOrCircle : RationalDistanceSets.RationalDistanceLineOrCircle (degreeBound 0) := elimInProof_3.line_or_circle

theorem transcendentalAlgebraMap_4 : CharZeroSquarefreeCondition := ComputableAckLeAckTheory.corollariesCurves_7.1

theorem transcendentalSingleLeSum : CharZeroTranscendentalCondition_3 := ComputableAckLeAckTheory.corollariesCurves_7.2

theorem genusBound_6 (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), IsCurveFunctionField F K ∧ 2 ≤ functionFieldGenus F K ∧
      IsModel (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.SquarefreeNatDegreeCondition_2 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.hprimRatFunc F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.transcendentalHspan (isAlgebraicZeroHcomapEq corollariesCurves hspanLinearMap) (linearMapToSpanSingleton hspanLinearMap)
    hspanLinearMap F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end Arithmetic.CurveBounds
