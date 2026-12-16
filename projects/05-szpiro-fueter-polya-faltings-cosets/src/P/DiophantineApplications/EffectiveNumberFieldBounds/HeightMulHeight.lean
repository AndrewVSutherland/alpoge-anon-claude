module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open AbcStatement

private theorem numBoundInProof_3 (F : Type) [Field F] [NumberField F] (q : ℚ) :
    ht (q : F) = Real.log (Height.mulHeight₁ q) := by
  rw [← eq_ratCast (algebraMap ℚ F) q, algebraMapIdentity_10, ht, Module.finrank_self, Nat.cast_one,
    div_one, Height.logHeight₁_eq_log_mulHeight₁]

theorem heightMulHeight_2 : NumberFieldCondition_16 := by
  intro F _ _ q g
  have hpos : 0 < Height.mulHeight₁ q := zero_lt_one.trans_le (Height.one_le_mulHeight₁ q)
  rw [numBoundInProof_3]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Real.log_le_log hpos (NaiveHeightLE.heightIff.mp h)).trans
      (Real.log_le_self (Nat.cast_nonneg g))
  · rw [NaiveHeightLE.heightIff, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp hpos] at h
    refine h.trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g

end Corollaries.EffectiveNumberFieldBounds
