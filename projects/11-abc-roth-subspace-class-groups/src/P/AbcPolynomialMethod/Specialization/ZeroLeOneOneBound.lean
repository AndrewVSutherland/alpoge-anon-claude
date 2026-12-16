import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.PowerBasisCoordinates.MNeArithmetic

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic NumberField Module
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

private theorem bBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem xLePow_11 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (bBound_9 hG _)

private theorem powBoundInProof_315 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact xLePow_11 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

private theorem subLePrimitiveElementConstant (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      varLocalHeight y ≤ Arithmetic.intLogHeight m + (2 * (d : ℝ) * (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) + d) * logDiscr
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := AbcToolkit.AlgOfSizeQuotOfSizeCondition.existsPolynomial F d hd
  have hD : 1 ≤ logDiscr F := AbcToolkit.AlgOfSizeQuotOfSizeCondition.oneBound_5
  have hK : varLocalHeight θ ≤ (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F := hT.lBound_3
  have hΔ : Arithmetic.intLogHeight Δ ≤ (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F := hT.hArithmeticBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mulEqSupport x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := AbsNormFinrankPosTheory.arithmeticBound_3 y _ hValueNonneg_26
  rw [hd, AbsNormFinrankPosTheory.arithmeticEqLog] at h1
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic.intLogHeight Δ + Arithmetic.intLogHeight m + d * varLocalHeight θ := by
    intro a _
    have r1 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.addBound_42 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : Arithmetic.intLogHeight (co x a % (Δ * m)) ≤ Arithmetic.intLogHeight (Δ * m) := by
      apply AbcToolkit.AlgOfSizeQuotOfSizeCondition.unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := AbcToolkit.AlgOfSizeQuotOfSizeCondition.arithmeticBound Δ m
    have zMod_4 := AbsNormFinrankPosTheory.powLeMul θ a
    have hboundaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_7 θ)
    linarith
  have hB : 0 ≤ Arithmetic.intLogHeight Δ + Arithmetic.intLogHeight m + d * varLocalHeight θ := by
    have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_15 Δ; have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_7 θ)
    linarith
  have h2 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.sumLeLog Finset.univ _ hB htermImpl
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Impl : ((d : ℝ) - 1) * Arithmetic.intLogHeight Δ ≤ d * Arithmetic.intLogHeight Δ := by nlinarith [AbcToolkit.AlgOfSizeQuotOfSizeCondition.valueNonneg_15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * Arithmetic.intLogHeight Δ ≤ d * ((DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankIdentity_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem primitiveElementConstantLePow (d : ℕ) :
    2 * (d : ℝ) * (DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [DiscrNeZeroZsmulEqMulTheory.explicitBounds_13]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

theorem HeightResidueShortCoversData.zeroLeOneOneBound : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.NumberFieldFinrankCondition_36 := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := subLePrimitiveElementConstant _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ logDiscr F := zero_le_one.trans (AbcToolkit.AlgOfSizeQuotOfSizeCondition.oneBound_5 (F := F))
  have h1 := primitiveElementConstantLePow (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast powBoundInProof_315 h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end ExplicitBounds.NumberFieldAbc.GrowthSteps
