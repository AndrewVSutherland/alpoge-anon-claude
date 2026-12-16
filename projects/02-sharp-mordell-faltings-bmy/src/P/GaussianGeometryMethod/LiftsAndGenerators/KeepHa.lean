import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound
import P.GaussianGeometryMethod.LiftsAndGenerators.HeightTransferCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace SubgroupEquivCondition_2

private theorem negAddRevEq {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) :
    u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem mulBoundInProof_113 {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (y : A.M.F) :
    RadialMetricAction.radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ 2 * RadialMetricAction.radius y.shiftByNegFirstMoment := by
  have hg : dist (g • y).shiftByNegFirstMoment 0 = dist y.shiftByNegFirstMoment 0 := by
    change dist (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment 0 = _
    rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]
    change dist (A.toMassActSubmoduleSystemChainData.actFiltration g (y.shift (-y.firstMoment))) 0 = _
    calc _ = dist (A.toMassActSubmoduleSystemChainData.actFiltration g (y.shift (-y.firstMoment))) (A.toMassActSubmoduleSystemChainData.actFiltration g 0) := by
          rw [A.toMassActSubmoduleSystemChainData.existsFilter]
      _ = _ := (A.toMassActSubmoduleSystemChainData.isometryInProof_2 g).dist_eq _ _
  have hb := RadialMetricAction.distBound y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment 0 0
  rw [RadialMetricAction.boxEqTop] at hb
  unfold RadialMetricAction.radius
  rw [← negAddRevEq]
  linarith

private theorem powIdentity_200 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end SubgroupEquivCondition_2

open SubgroupEquivCondition_2 in
theorem keepHa : HeightTransferCondition_54 := by
  intro hT numInProof_5 A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.bGt.nonneg
  have submoduleInProof_243 : 0 ≤ S.lamBinEntropy := by unfold SubReadSurjReadData.lamBinEntropy; positivity
  have dDvdT : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.SubmoduleCondition y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have homogeneousComponentMemMove := (numInProof_5 S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.algebraicIndependentEqZero := by linarith
    have hle := hΦ.le y _ low hε fun l => homogeneousComponentMemMove (h l) (keep l)
    have k1Impl : a₁ * (2 * δ + 2 * e + S.algebraicIndependentEqZero) ≤ a₁ * (2 * δ + 2 * (e + S.algebraicIndependentEqZero)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
    have D0Impl : 0 ≤ A.D y := A.valueNonneg_4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapInProof_151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2Impl : 2 ^ j * ((2 * D + S.lamBinEntropy) + S.lamBinEntropy) ≤ S.TrdegOverCondition := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.lamBinEntropy) + S.lamBinEntropy) = 2 ^ (j + 1) * (D + S.lamBinEntropy) := by ring
      rw [e2]; exact hD
    have hMaxBound_2 : D + S.lamBinEntropy ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SubmoduleCondition y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨⟨g, hoff, hIsSymmEqMatrix⟩, -⟩ := numInProof_5 S I₀ I y δ e m hI low hsym
    have fg : A.RangeStepCondition (g • y) := xEqZero.valuationStrictBound g
    have logLeNatAbs : BinaryForms.IsIntegerStepWithin (g • y) ρ := Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot ly g
    have Dg : A.D (g • y) = A.D y := A.actNatAbsEq g xEqZero
    have hMonoIdentity_8 : S.SubmoduleCondition (g • y) := ⟨fg, logLeNatAbs.mono hRStrictBound, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hMonoIdentity_8
    have hb := hΦ.box y (g • y) low hMonoIdentity_8
    have hi := hΦ.inv g y hoff low
    have mvPolynomialInProof_15 : BinaryForms.IsIntegerStepWithin (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box logLeNatAbs
    have SizedSubringUnivDescPochhammerClass : A.D (y ⊞₂ g • y) ≤ 2 * D + S.lamBinEntropy := by linarith
    have heImpl : 0 ≤ 2 * e + S.algebraicIndependentEqZero := by linarith
    have hLe_2 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lamBinEntropy_2 + ((j : ℝ) + 1) * S.lamBinEntropy_2 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.lamBinEntropy) (√2 * δ) (2 * e + S.algebraicIndependentEqZero) (m + S.lamBinEntropy_2)
      ⟨xEqZero.box fg, mvPolynomialInProof_15, SizedSubringUnivDescPochhammerClass⟩ algebraMapInProof_151 hD2Impl hIsSymmEqMatrix hLe_2 heImpl hm'
    rw [powIdentity_200] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := RadialMetricAction.radius y.shiftByNegFirstMoment
    have hY : 0 ≤ Y := RadialMetricAction.valueNonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1Impl : (a₀ + j * a') * RadialMetricAction.radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (mulBoundInProof_113 g y) hc
    have k2Impl : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
