module

public import P.ResidueGeometry.GroupActionModules.FrangeAct

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem subfieldEqA : onePointZMod_8 a b c (0 : PrimeFieldClosure p) = a := by
  simp [onePointZMod_8]
theorem subfieldEqB : onePointZMod_8 a b c (1 : PrimeFieldClosure p) = b := by
  simp [onePointZMod_8]
theorem onePointEqC : onePointZMod_8 a b c ∞ = c := by
  simp [onePointZMod_8]
theorem subfieldIff_4 {P : OnePoint (PrimeFieldClosure p) → Prop} : (∀ v ∈ onePointZMod_3 p, P v) ↔
    P (0 : PrimeFieldClosure p) ∧ P (1 : PrimeFieldClosure p) ∧ P ∞ := by
  simp [onePointZMod_3]

abbrev elimBoundMembership (s : OnePoint (PrimeFieldClosure p)) : M.F := frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s

theorem subfieldIdentity_7 (s : PrimeFieldClosure p) : elimBoundMembership b a c (1 - s : PrimeFieldClosure p) = elimBoundMembership a b c s := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : PrimeFieldClosure p, γ • (t : OnePoint (PrimeFieldClosure p)) = ((1 - t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (onePointZMod_3 p).image (γ • ·) = onePointZMod_3 p := by
    simp [onePointZMod_3, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold elimBoundMembership
  rw [← imageIdentity p (onePointZMod_3 p) (onePointZMod_8 a b c) s γ, hN, hγ]
  refine rangeConditionOnePointEq _ _ _ _ _ (subfieldIff_4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), subfieldEqA, subfieldEqB]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), subfieldEqA, subfieldEqB]
  · rw [inv_smul_eq_iff.2 hi.symm, onePointEqC, onePointEqC]

section DerivationParCondition
variable {a b c} {N : MatrixZModCondition M} (ha : N.DifferentiableOnIccCondition a) (hb : N.DifferentiableOnIccCondition b) (hc : N.DifferentiableOnIccCondition c)
  (s : OnePoint (PrimeFieldClosure p))
include ha hb hc
private theorem subfieldIffTopMem : ∀ v ∈ onePointZMod_3 p, N.DifferentiableOnIccCondition (onePointZMod_8 a b c v) := by
  exact subfieldIff_4.2 ⟨by rwa [subfieldEqA], by rwa [subfieldEqB], by rwa [onePointEqC]⟩
theorem topKeep : N.DifferentiableOnIccCondition (elimBoundMembership a b c s) := by
  exact onePointLab p _ _ s N.topInProof (subfieldIffTopMem ha hb hc)
theorem keepSumIdentityEq : elimBoundMembership a b (c ⊞₂ N.up) s = elimBoundMembership a b c s ⊞₂ N.up := by
  classical
  have key := sumIdentity_6 p (onePointZMod_3 p) (onePointZMod_8 a b c) s N.topInProof (subfieldIffTopMem ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ onePointZMod_3 p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [onePointZMod_3], one_smul] at key
  rw [← key]
  exact rangeConditionOnePointEq _ _ _ _ _ (subfieldIff_4.2 ⟨by simp [subfieldEqA, RadialMetricAction.valueEqZero_3],
    by simp [subfieldEqB, RadialMetricAction.valueEqZero_3], by simp [onePointEqC]⟩)
end DerivationParCondition

theorem actSubfieldIffEq {m : ℕ} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m M κ) (g : stableGLModPow p m) (s : OnePoint (PrimeFieldClosure p)) :
    X.a g • elimBoundMembership a b c s = elimBoundMembership (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (appRangeCondition p _ _ s (X.act.hom g) (X.act.logLeNatAbs g Unit)).symm.trans
    (rangeConditionOnePointEq _ _ _ _ _ fun v _ => ?_)
  unfold onePointZMod_8
  split_ifs <;> rfl

end ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
