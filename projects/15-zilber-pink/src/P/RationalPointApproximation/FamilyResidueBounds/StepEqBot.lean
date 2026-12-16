module

public import P.RationalPointApproximation.FamilyResidueBounds.RedRes
public import P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem lipschitzWithGtMatrix {L : Type} [CompleteRankLattice L] (x : L2Filtration L) :
    LipschitzWith (Real.toNNReal (radius x)) fun y : L2Filtration L => conePairing x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (valueNonneg x)]
  exact matrixLeDist_2 x y y'


theorem constBound {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const (⊤ : M.Sub Unit) :=
  SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqTop e]; exact le_top

theorem constBound_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) : SaturatedFamily.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqBot_2 e]; exact bot_le

theorem valueNeZero_4 {K : Type} [Field K] (s : OnePoint K) : BinaryForms.homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem stepEqBot_5 {L : Type} [CompleteRankLattice L] {y : L2Filtration L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end ZeroFreeHalfPlane
