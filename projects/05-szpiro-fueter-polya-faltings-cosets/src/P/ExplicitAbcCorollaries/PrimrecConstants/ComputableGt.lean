module
public import P.ExplicitAbcCorollaries.PrimrecConstants.Computable
public import P.ExplicitAbcCorollaries.IntegerCorollaries.Computable
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableGt
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableRange
public import P.ExplicitAbcCorollaries.SquarefreeGaps.Computable
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableGt2
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticExplicitInequalities
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NatAbsNatCast

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem corollariesInProof_350 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    PrimeConditionCondition_13 (arithmeticExplicitInequalities_29 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact natAbsNatCast (K 9) (Corollaries.corollariesInProof_174 (by norm_num) h')

theorem iocConditionCardCondition {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : NaturalInequalityAtCondition K) (hT : ArithmeticCondition_44 T) :
    SquarefreeGapMomentRate (factorialInProof_60 T) ∧ IocCondition (factorialInProof_71 T) ∧
      PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 K) ∧ ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 K) ∧
      PrimeConditionCondition_13 (arithmeticExplicitInequalities_29 K) ∧
      NatAbsLogCondition (arithmeticExplicitInequalities_8 (K 0)) ∧
      NatAbsCondition_3 (arithmeticExplicitInequalities_10 (K 0)) ∧ CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 T) ∧
      CardCondition_25 (rangeInProof_20 K) ∧ NonWallSunSunBound 10 (nonWallSunSunThreshold (K 63)) :=
  ⟨primeIccHdiffHN (factorialInProof_163 hT), iocCondition hT,
    iccFilter_4 hK, arithmeticExplicitInequalities_40 hK, corollariesInProof_350 hK, 
    onePos_2 hK, onePos_5 hK, arithmeticExplicitInequalities_41 hT, cardConditionRange hK,
    (computableInProof_21 hK).1⟩

theorem computableGt_71 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (squarefreeGapRate (factorialInProof_60 T)) ∧ Computable₂ (factorialInProof_71 T) ∧
      Computable (arithmeticExplicitInequalities_14 K) ∧ Computable (arithmeticExplicitInequalities_8 (K 0)) ∧
      Computable₂ (arithmeticExplicitInequalities_10 (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_13 T x.1 x.2.1 x.2.2) ∧
      Computable (rangeInProof_20 K) ∧ Computable nonWallSunSunThreshold :=
  have hR := computableGt_49 hT
  have hP := computableRange_3 hK
  ⟨computableInProof_27 hR.2.1, hR.2.2.1, computableInProof_28 hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    primrecToComp_2⟩

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
