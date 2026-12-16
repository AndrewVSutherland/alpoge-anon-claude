import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

open scoped NNReal BigOperators
namespace Arithmetic.E.UnivFilterCondition.filterInProof.Top
open Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.UnivFilterCondition ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

theorem arithmeticFilter : SubmoduleConditionCondition_15 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP logHeightInProof_8
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem haMatrix : SubmoduleConditionCondition_16 := by
  intro _ _ _ numInProof_5 A d n S I Φ a a' μ hΦ ha ha' hμ hByIdentity_2 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have matrixInProof_11 : 0 ≤ S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have htrImpl : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hLe_89 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 _ _ _
    have hD0 := d.valueNonneg_4 xEqZero
    simp only [pow_zero, one_mul] at hρ hMaxBound_2
    have low : S.SubmoduleCondition y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := valueNonneg y.shiftByNegFirstMoment
    have h2 : 0 ≤ a' * radius y.shiftByNegFirstMoment := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 hsym he hm
    have hD0 := d.valueNonneg_4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapInProof_151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hMaxBound_2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.lamBinEntropy_2 := mul_nonneg (Nat.cast_nonneg j) hByIdentity_2
    have hDD : D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SubmoduleCondition y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    have logBound : m + 2 * S.lamBinEntropy_2 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, hIsSymmEqMatrix⟩ := numInProof_5 S I y e m low hsym he logBound
    have fg : A.IsFiniteStepGenerated (g • y) := xEqZero.valuationStrictBound g
    have logLeNatAbs : BinaryForms.IsIntegerStepWithin (g • y) S.ratFuncSubmodule := TransIsBigOCeilLtAddOneTheory.mapTopMapBot (ly.mono hRStrictBound) g
    have hSupportMonomialIdentity_2 : BinaryForms.IsIntegerStepWithin (g • y) ρ := TransIsBigOCeilLtAddOneTheory.mapTopMapBot ly g
    have Dg : d.D (g • y) = d.D y := d.actNatAbsEq g xEqZero
    have hMonoIdentity_8 : S.SubmoduleCondition (g • y) := ⟨fg, logLeNatAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoIdentity_8
    have hi := hΦ.inv g y hoff low
    have subringInProof_8 : A.IsFiniteStepGenerated (y ⊞₂ g • y) := xEqZero.box fg
    have mvPolynomialInProof_15 : BinaryForms.IsIntegerStepWithin (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box hSupportMonomialIdentity_2
    have prodMulDistribHprod := TransIsBigOCeilLtAddOneTheory.logBound_70 d c0 S.hA.box S.one_le xEqZero fg (ly.mono hRStrictBound) logLeNatAbs
    have SizedSubringUnivDescPochhammerClass : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := by linarith
    have hPowIdentity_395 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤
        S.TrdegOverCondition := by linarith
    have heImpl : 0 ≤ 2 * e + S.algebraicIndependentEqZero := by linarith
    have scInProof_2 : m + S.lamBinEntropy_2 + 2 * (j : ℝ) * S.lamBinEntropy_2 < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) (2 * e + S.algebraicIndependentEqZero)
        (m + S.lamBinEntropy_2)
      subringInProof_8 mvPolynomialInProof_15 SizedSubringUnivDescPochhammerClass algebraMapInProof_151 hPowIdentity_395 hIsSymmEqMatrix heImpl scInProof_2
    have hq1Impl : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have hq0Impl : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha hq1Impl
    have ht0Impl : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with hTdef
    set s := Real.sqrt 2 with hs
    set Y := radius y.shiftByNegFirstMoment with hAlgebraMapEqAeval
    set Z := radius (y ⊞₂ g • y).shiftByNegFirstMoment with spaceInProof_38
    have hY : 0 ≤ Y := valueNonneg _
    have hPowEqLeTrans_3 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.algebraicIndependentEqZero := by linarith
    have k2Impl : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.algebraicIndependentEqZero)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hPowEqLeTrans_3
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5 : t * (4 * e + S.algebraicIndependentEqZero) ≤ a * (4 * e + S.algebraicIndependentEqZero) := mul_le_mul_of_nonneg_right htle hc
    have k6 : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.algebraicIndependentEqZero) := mul_nonneg (by linarith) (by linarith)
    have frameInProof_6 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have frameInProof_7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.algebraicIndependentEqZero) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end Arithmetic.E.UnivFilterCondition.filterInProof.Top
