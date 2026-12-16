module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.PrimewiseSpans.DistLeLog
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem metricClosedBall_2 {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    IsCompleteCAT0.IsClosedConvexNonempty (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := IsCompleteCAT0.dist_sq_geodesicPoint_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have ht0Impl : 0 ≤ t := ht.1
  have ht1Impl : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg ht0Impl ht1Impl) (sq_nonneg _)
  have hsq : dist x (IsCompleteCAT0.geodesicPoint y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 ht1Impl, mul_le_mul_of_nonneg_left hz2 ht0Impl]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem distLeCard_25 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ α i μ, A α i μ ≤ ϱ) {F F' : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) (hF' : IsUniformLocal F') {τ'' : ℝ}
    (hτ : ∀ α, eventProbability (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.lNeCard IsSymmSubCondition n A F) (Cone.lNeCard IsSymmSubCondition n A F') ≤
      4 * ϱ * Fintype.card σ * toFunToLex τ'' (n * Real.log p) := by
  have hu := (iffCardSubmoduleIndep (E := fun α o => F o α)).1 hF
  have hu' := (iffCardSubmoduleIndep (E := fun α o => F' o α)).1 hF'
  have htermImpl : ∀ α, dist (spanRange IsSymmSubCondition n (A α) fun o => F o α) (spanRange IsSymmSubCondition n (A α) fun o => F' o α) ≤
      4 * ϱ * toFunToLex τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.distLeMul_5 (S := IsSymmSubCondition) (hA α) (ϱ := ϱ) (fun μ _ => hLamBound_3 α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.evalEqZero (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := binEntropyBound_2 hloc 0
    have hpr : (eventProbability fun o => F o α - F' o α ≠ 0) = eventProbability fun o => F o α ≠ F' o α :=
      ExportDependsOnTheory.propextSubmoduleEq fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := ExportDependsOnTheory.valueNonneg_6 (fun o => F o α ≠ F' o α)
    have h1 := ExportDependsOnTheory.oneBound_8 (fun o => F o α ≠ F' o α)
    have hb := binEntropyLePow h0 h1
    have hr : (eventProbability fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [toFunToLex]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.lNeCard IsSymmSubCondition n A F) (Cone.lNeCard IsSymmSubCondition n A F')
      ≤ ∑ α ∈ Finset.univ, dist (spanRange IsSymmSubCondition n (A α) fun o => F o α) (spanRange IsSymmSubCondition n (A α) fun o => F' o α) :=
        distBound_7 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * toFunToLex τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => htermImpl α
    _ = 4 * ϱ * Fintype.card σ * toFunToLex τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem distLeCard_3 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ α i μ, A α i μ ≤ ϱ) {F : MixedSampleSpace → σ → ZMod (p ^ n)} (hF : IsUniformLocal F) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (isSymmInProof_32 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, eventProbability (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.lNeCard IsSymmSubCondition n A F) (projFixedByStabilizer Z (Cone.lNeCard IsSymmSubCondition n A F)) ≤
      4 * ϱ * Fintype.card σ * toFunToLex (2 * τ') (n * Real.log p) := by
  have hu := (iffCardSubmoduleIndep (E := fun α o => F o α)).1 hF
  have hValueNonneg_21 : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * toFunToLex (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have homogeneousComponentMemMove : ∀ g : mixedRenamingGroup, moveVar g Z = Z → ∀ α, eventProbability (fun o => F o α ≠ moveVar g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      AbsSubLeExpectEqSumDivCardTheory.locGt (hu.1 α).1 hZImpl (fun x y => x ≠ f α y)
    have hC : eventProbability (fun o => moveVar g F o α ≠ f α (Z o)) = eventProbability (fun o => F o α ≠ f α (Z o)) := by
      rw [← locIdentity_2 g hloc]
      congr 1
      funext o
      simp only [moveVar, Function.comp_apply, hZ']
    calc eventProbability (fun o => F o α ≠ moveVar g F o α)
        ≤ eventProbability (fun o => F o α ≠ f α (Z o)) + eventProbability (fun o => moveVar g F o α ≠ f α (Z o)) :=
          AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := hZImpl
  obtain ⟨J, hJImpl⟩ := hF.1
  have hHcoordEachIdentity : DependsOn F ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    hJImpl.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have cardinalInProof_2 : DependsOn Z ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hlive : RenamingDisjointCondition (I ∪ J) (Cone.lNeCard IsSymmSubCondition n A F) := (Cone.submoduleMatrix_15 IsSymmSubCondition hA hF).renamingZIdentity hHcoordEachIdentity
  have hmem := DependsOnIndATheory.aMembership_9 (I₀ := ∅) (Finset.disjoint_empty_right _) cardinalInProof_2 hlive
    (metricClosedBall_2 (Cone.lNeCard IsSymmSubCondition n A F) hValueNonneg_21) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.spanIdentityEqv IsSymmSubCondition hA).eqv g F hF, dist_comm]
      exact distLeCard_25 IsSymmSubCondition hA hLamBound_3 hF (hF.locInProof g) (homogeneousComponentMemMove g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end ZeroFreeHalfPlane
