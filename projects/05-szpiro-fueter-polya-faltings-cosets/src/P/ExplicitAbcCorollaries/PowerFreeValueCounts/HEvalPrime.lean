module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition3

public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Polynomial Arithmetic.IntegerAbcCorollaries

namespace ArithmeticExplicitInequalities_4

private theorem powIdentity_985 {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end ArithmeticExplicitInequalities_4

open ArithmeticExplicitInequalities_4 in
theorem hEvalPrime : ArithmeticExplicitInequalities_4 := by
  intro hunitInProof_6 hEval R finrankInProof_27 f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have hkInProof : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hValueEqZero_15 : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (idealInProof_18 S k : ℝ) * (naturalRadical k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((naturalRadical k * idealInProof_18 S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (hunitInProof_6 S k hkInProof)
    rw [mul_comm]
    calc (naturalRadical k : ℝ) * idealInProof_18 S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hValueEqZero_15]; exact hEval f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := finrankInProof_27 f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ idealInProof_18 S k := by positivity
  have key : (idealInProof_18 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (arithmeticExplicitInequalities_31 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (idealInProof_18 S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (idealInProof_18 S k : ℝ) * ((R f.natDegree H j : ℝ) * (naturalRadical k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((idealInProof_18 S k : ℝ) * (naturalRadical k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (arithmeticExplicitInequalities_31 R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [powIdentity_985 hx f.natDegree δ, arithmeticExplicitInequalities_31]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
