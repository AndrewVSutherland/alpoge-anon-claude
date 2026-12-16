module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.IntegralPointCorollaries.FinrankFinrankPos
public import P.EffectiveFunctionFields.IntegralPointCorollaries.ErrHcard
public import P.EffectiveFunctionFields.IntegralPointCorollaries.RootSum2
public import P.EffectiveFunctionFields.IntegralPointCorollaries.RootSum
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition3
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition2
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition5
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition4
public import P.EffectiveFunctionFields.IntegralPointCorollaries.ErrErr
public import P.EffectiveFunctionFields.IntegralPointCorollaries.NumberFieldLogCondition
public import P.EffectiveFunctionFields.IntegralPointCorollaries.TwoNeZeroDivNeZero
public import P.EffectiveFunctionFields.IntegralPointCorollaries.PowDistinctFin
public import P.EffectiveFunctionFields.IntegralPointCorollaries.HprimRatFunc
public import P.EffectiveFunctionFields.IntegralPointCorollaries.TranscendentalHspan

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

theorem hiterHliftMap (facts : LiftCondition_37) (smooth : CharZeroTranscendentalCondition_2) (formsImpl : CharZeroLinearIndependentCondition)
    (trace : NumberFieldIsIntegralCondition) (G G' : ℕ → ℕ) (hG : ValuationCondition G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (CorollariesCondition_4 G → SIntegralPointsBound (G' 0) ∧ NumberFieldEncardCondition_3 G' ∧ CastRingHomCoeffCondition G') ∧
      (CorollariesCondition_5 G → NumberFieldIntegralPointsBound G') ∧ (NumberFieldGenusCondition G → NumberFieldEncardCondition_2 G') := by
  obtain ⟨-, -, -, hiterImpl, -, -, -, hlift, -, -, -⟩ := iterateSuccPos G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (hiterImpl _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have leRfl_3 : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have hLiftEqHlift : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := hiterImpl 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have hPowEqFacts : NumberFieldIntermediateField G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := errHcard twoNeZeroDivNeZero powDistinctFin finrankFinrankPos_32
  refine ⟨fun hF => ?_, fun hS => rootSum powDistinctFin finrankFinrankPos_32 sum G^[99] G' leRfl_3 hPowEqFacts
    (errInProof_7 hS le₁), fun hP => liftCondition_189 hprimRatFunc (transcendentalHspan smooth formsImpl trace) G G'
    lift₀ hP⟩
  have weak := rootSum_2 powDistinctFin finrankFinrankPos_32 sum G^[99] G' leRfl_3 hPowEqFacts (errMulLeMulOfNonnegRight hF le₁)
  exact ⟨weak.1, weak.2, liftCondition_168 _ G' (lift 2 (by norm_num)) (liftCondition_156 G^[99] _ hLiftEqHlift
    (liftCondition_103 G G^[99] ⟨hG, fun b => le_rfl⟩) (errMulLeMulOfNonnegRight hF le₁))⟩

private theorem liftLePow_2 {G G' : ℕ → ℕ} (hG : ValuationCondition G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, hiterImpl, -, -, -, hlift, -, -, -⟩ := iterateSuccPos G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((hiterImpl _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := hiterImpl 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem hGFacts (facts : LiftCondition_37) (G G' : ℕ → ℕ) (hG : ValuationCondition G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : CorollariesCondition_4 G) : NumberFieldLogCondition_15 G' :=
  finrankInProof_12 powDistinctFin finrankFinrankPos_32
    (errHcard twoNeZeroDivNeZero powDistinctFin finrankFinrankPos_32) G^[99] G' (liftLePow_2 hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (errMulLeMulOfNonnegRight hF (liftLePow_2 hG hG').2)

theorem factsSmooth (facts : LiftCondition_37) (smooth : CharZeroTranscendentalCondition_2) (formsImpl : CharZeroLinearIndependentCondition)
    (trace : NumberFieldIsIntegralCondition) : CorollariesIntegralCondition := by
  intro G G' hJImpl
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := iterateSuccPos G hJImpl.1
  exact hiterHliftMap facts smooth formsImpl trace G G' hJImpl.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := hJImpl.2 b; rwa [Function.iterate_one] at h)

theorem existsComputable_5 (facts : LiftCondition_37) (smooth : CharZeroTranscendentalCondition_2) (formsImpl : CharZeroLinearIndependentCondition)
    (trace : NumberFieldIsIntegralCondition) (G : ℕ → ℕ) (hG : ValuationCondition G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (CorollariesCondition_4 G → SIntegralPointsBound (G' 0) ∧ NumberFieldEncardCondition_3 G' ∧ CastRingHomCoeffCondition G' ∧ NumberFieldLogCondition_15 G') ∧
        (CorollariesCondition_5 G → NumberFieldIntegralPointsBound G') ∧ (NumberFieldGenusCondition G → NumberFieldEncardCondition_2 G') := by
  obtain ⟨h₁, h₂, h₃⟩ := hiterHliftMap facts smooth formsImpl trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    hGFacts facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end Corollaries.Integral
