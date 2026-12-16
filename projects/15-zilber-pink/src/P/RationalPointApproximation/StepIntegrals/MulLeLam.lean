module

public import P.RationalPointApproximation.StepIntegrals.BoxExport

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (submoduleInProof_12 subIff_2 lamBound cBound subIff_20 aevalIdentity_9)
export _root_.ArithmeticProofFramework.ResidueGeometry (cLeLam)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (t tiImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

theorem lamIdentity_5 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.polynomialMvPolynomial c : ℝ) = s.tiImpl c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem lamIdentity_8 {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.tiImpl (a + b) * s.lam ^ b = s.tiImpl a := by
  rw [Sc.tiImpl, Sc.tiImpl, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem arithmeticLeLam {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.subringMembership ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [hiN, Real.coe_toNNReal', hiEnd]
  exact max_le (by nlinarith) (by linarith)

theorem mulLeLam_2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in subIff_2, ∀ r : ℕ, (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.boxSubmoduleZMod C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.boxSubmoduleZMod C₀ + 1 ∧
      ∀ p : submoduleInProof_12 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.boxSubmoduleZMod C₀ + 1 := by
  filter_upwards [cLeLam 1, cBound 8, subIff_20 60, lamBound 80 60, lamBound 16 52,
    aevalIdentity_9 (3 * C₀ + 2) 1] with s hl hJImpl hA h80 expInProof_148 differentiableOnEqExp r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.tiImpl 16 * s.lam ^ 16 = 1 := lamIdentity_8 lp 0 16
  rw [lamIdentity_5 lp.le] at hr
  have hLamEqBy_11 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have hLamEqPowLePowRight_3 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have SubringSubfieldCondition : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have IdealCondition : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (hJImpl.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.boxSubmoduleZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have S2Impl : s.J ^ (3 * C₀) < s.boxSubmoduleZMod C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨hLamEqBy_11, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | residueEqZero
    · simpa using lp.le
    have x : 2 * ((s.boxSubmoduleZMod C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have xNeZeroIsHomogeneousXNotMem : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg xNeZeroIsHomogeneousXNotMem (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 hJImpl)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using differentiableOnEqExp
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg hLamEqBy_11 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
