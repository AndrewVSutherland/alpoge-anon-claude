module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition
public import Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open scoped ENNReal

theorem eNNReal_6 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ analyticAtMatrix p v)⁻¹ := by
  rw [← WittVectorDegrees.prodIdentity_9]
  unfold eNNReal_3
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem eNNReal_14 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [eNNReal_6]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : analyticAtMatrix p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def arithmeticSubmoduleMatrix_67 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem powIdentity_246 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmoduleMatrix_67 N ^ N = 2⁻¹ := by
  unfold arithmeticSubmoduleMatrix_67
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem valuePos_106 (N : ℕ) : 0 < arithmeticSubmoduleMatrix_67 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem oneStrictBound_27 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmoduleMatrix_67 N < 1 := by
  by_contra h
  have h1 : 1 ≤ arithmeticSubmoduleMatrix_67 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [powIdentity_246 hN] at h1
  exact absurd h1 (by norm_num)

end Arithmetic.WittVectorMethod.CharPAuxiliary

theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_2 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.ENNRealENNRealCondition_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic.WittVectorMethod.CharPAuxiliary.oneStrictBound_27 hN
  exact ⟨_, Arithmetic.WittVectorMethod.CharPAuxiliary.valuePos_106 _, hx, Arithmetic.WittVectorMethod.CharPAuxiliary.powIdentity_246 hN,
    Arithmetic.WittVectorMethod.CharPAuxiliary.eNNReal_14 p hx⟩
