module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.CAT0Geometry.DistBound2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace HrightHleftTheory

theorem distIdentity_99 (g : mixedRenamingGroup) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, radius (g • z) ^ 2 = radius z ^ 2 := fun z => by
    rw [← matrixEqPow, ← matrixEqPow, matrixIdentity_11]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.integrableOnEqIoi, hn, hn, matrixIdentity_11]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem distIdentity_168 {Γ : Type} [Fintype Γ] (y y' : FamImpl w Γ) (X X' : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := InjInjectivePadicValNatData.mulEqFderiv hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, distIdentity_99]

theorem yIdentity_10 {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem xIdentity_162 (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end HrightHleftTheory

open HrightHleftTheory in
theorem distBound_104 {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ famZMod_33 y₂' : FamImpl w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd y₁) famZMod_33 ε)
    (h₂ : CondSuccCondition (toExtLeMatrix 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : MixedSampleSpace → Θ × Φ} (hY : IsUniformLocal Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (famZMod_33.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((toExtLeMatrix 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add famZMod_33 y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (famZMod_33.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (famZMod_33.Y Y) (y₂'.Y Y) with hD'
  set m : FamImpl w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : MixedSampleSpace → Θ × Φ, m.Y X = ArithmeticProofFramework.IsCompleteCAT0.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [RadialMetricAction.midIdentity]
    rfl
  have hMid : CondSuccCondition m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold ArithmeticProofFramework.IsCompleteCAT0.mid
    rw [ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory.distIdentity_13 _ _ ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory.latticeIffDen, distIdentity_168 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have hMid_2 : CondSuccCondition m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold ArithmeticProofFramework.IsCompleteCAT0.mid
    rw [ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory.distIdentity_16 _ _ ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory.latticeIffDen, distIdentity_168 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (toExtLeMatrix 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (famZMod_33.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (CondSuccCondition.toExtLeMatrix 1 Prod.fst Prod.snd hMid Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (CondSuccCondition.toExtLeMatrix 1 Prod.fst Prod.snd hMid_2 Y hY) (h₂ Y hY))
  have hcnImpl := ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory.distBound_20 (famZMod_33.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have hfam : m.smul 2 = add y₁ y₂ := yIdentity_10 (funext fun X => xIdentity_162 _)
  have hleft : (toExtLeMatrix 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← hfam, hp, ← smulIdentity_6 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add famZMod_33 y₂').Y Y = (2 : ℝ≥0) • ArithmeticProofFramework.IsCompleteCAT0.mid (famZMod_33.Y Y) (y₂'.Y Y) := by
    rw [RadialMetricAction.midIdentity, xIdentity_162]
    rfl
  rw [hleft, hright, RadialMetricAction.distIdentity]
  have ha0 : 0 ≤ dist p (famZMod_33.Y Y) := dist_nonneg
  have hb0Impl : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (famZMod_33.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hsbImpl : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ hb0Impl hb 2
  have hPowEqMulLeMulOfNonnegLeft_6 : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [hcnImpl, hsa, hsbImpl, hd, hPowEqMulLeMulOfNonnegLeft_6]

end ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory
