module
public import P.GaussianGeometryEstimates.Ultralimits.RepFactorization
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.GaussianGeometryEstimates.Ultralimits.XIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction OfBoundTransIsLittleOTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem csInfLeInlConditionLe {x : S.X} {y} (h : S.InlCondition y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (IntegralIdentityLogCondition.tendstoBound_3 h'.1).2⟩ ⟨y, h, rfl⟩
theorem inlConditionIdentity (x : S.X) : ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := cBound_9 (S.inlConditionRep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.InlCondition y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.inlConditionRep x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.csInfLeInlConditionLe hy)⟩
theorem inlConditionEqSupportMonomial {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a) :
    ∃ y, S.InlCondition y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.inlConditionIdentity x
  have range := TransIsBigOCeilLtAddOneTheory.addEqFilter (fun i => by positivity)
    ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, lab⟩ := existsLabRange hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.csInfLeInlConditionLe hy'), lab⟩
theorem valueNonneg_4 (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.inlConditionIdentity x
  exact hD ▸ (IntegralIdentityLogCondition.tendstoBound_3 hy.1).2
private theorem mulBoundInProof_193 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.inlConditionIdentity x
  obtain ⟨y', hy', le, -⟩ := InlCondition.smul hy t
  exact (S.csInfLeInlConditionLe (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem natAbsEqMul_2 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.mulBoundInProof_193 t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.valueNonneg_4 (0 • x)
  · have back := S.mulBoundInProof_193 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem repLeastLe_2 (g : ProjectiveVarietiesImpl) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.inlConditionIdentity x
  obtain ⟨hy', e⟩ := InlCondition.valuationStrictBound hy g
  exact (S.csInfLeInlConditionLe (x := g • x) hy').trans (e.trans hD).le
theorem antisymmInvSmulSmulEq (g : ProjectiveVarietiesImpl) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.repLeastLe_2 g x) (by simpa using S.repLeastLe_2 g⁻¹ (g • x))
theorem addBound_47 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.inlConditionIdentity x
  obtain ⟨y', hy', hD'⟩ := S.inlConditionIdentity z
  obtain ⟨h, le⟩ := InlCondition.box hy hy'
  exact (S.csInfLeInlConditionLe (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem lowerSemicontinuousInProof : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := cBound_9 (S.inlConditionRep x) (c := c) fun ε hε => by
    obtain ⟨x', hx', isOpenMemTarget⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.inlConditionIdentity x'
    exact ⟨x'.1, x'.2, y', hy', isOpenMemTarget, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.csInfLeInlConditionLe hy).trans le
theorem repLeastLe (a : ℝ≥0) (x : S.X) : S.D (S.inlConditionLeDist a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.inlConditionIdentity x
  obtain ⟨y', hy', le, -⟩ := InlCondition.inlConditionLeDist hy a
  exact (S.csInfLeInlConditionLe (x := S.inlConditionLeDist a x) hy').trans (le.trans hD.le)
theorem shortLipschitzWithLe (a : ℝ≥0) (x : S.X) : idealEqLog (S.inlConditionLeDist a x) ≤ idealEqLog x := by
  have fix : S.filterInProof_12 a 0 = 0 :=
    xIdentity_56 (repEqZero_2 (S := S)) (.of_forall fun _ => TransIsBigOCeilLtAddOneTheory.existsFilter_2 _)
  have short := (lipschitzWithInProof_6 S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem tendstoGtAtTop_11 (x : S.X) : Tendsto (fun a => S.inlConditionLeDist a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', isOpenMemTarget⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (lipschitzWithInProof_6 S a').dist_le_mul x.1 x'
  rw [xIdentity_65 ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt isOpenMemTarget) (dist_comm x.1 x' ▸ isOpenMemTarget)).trans_eq (add_halves ε))
theorem denseInProof_11 : Dense (⋃ a, S.isBoundedAtImInftyGtModularForm a) := fun x =>
  mem_closure_of_tendsto (S.tendstoGtAtTop_11 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.filterMemLam a x.1 x.2⟩)
end IndepCondition

end ArithmeticProofFramework.Ultralimits
