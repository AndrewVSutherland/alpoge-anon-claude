module

public import P.MetricUltralimits.CAT0Ultralimits.MkCongr2
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, RadialMetricAction (X i)] {s : I → ℝ}
theorem filterLeC_5 (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h := RadialMetricAction.valuationIdentity_3 a (x.val i)
  simp only [RadialMetricAction.radius] at h
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def distTendstoNhdsUnique (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, filterLeC_5 a x⟩
private theorem distIdentity_143 (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    dist (mk (distTendstoNhdsUnique a x)) (mk (distTendstoNhdsUnique a y)) = a * dist (mk x) (mk y) := by
  refine tendsto_nhds_unique (tendstoGtDist _ _) (((tendstoGtDist x y).const_mul (a : ℝ)).congr
    fun i => ?_)
  show _ = |s i| * dist (a • x.val i) (a • y.val i)
  rw [RadialMetricAction.distIdentity]
  ring
theorem separationQuotientMkEqMkEq (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (distTendstoNhdsUnique a x) = mk (distTendstoNhdsUnique a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  rw [← dist_eq_zero, distIdentity_143, hxy, dist_self, mul_zero]
def smul (a : ℝ≥0) : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s → separationQuotientUltrafilter 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (distTendstoNhdsUnique a x)) (separationQuotientMkEqMkEq a)
def aevalIff : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem smulEqX (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  show mk (distTendstoNhdsUnique 1 x) = mk x
  exact mk_congrImpl (Eventually.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem smulIdentity_14 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  show mk (distTendstoNhdsUnique (a * b) x) = mk (distTendstoNhdsUnique a (distTendstoNhdsUnique b x))
  exact mk_congrImpl (Eventually.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 0 x = aevalIff := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  show mk (distTendstoNhdsUnique 0 x) = mk ⟨fun _ => 0, 0, by simp⟩
  exact mk_congrImpl (Eventually.of_forall fun i => RadialMetricAction.zero_smul' (x.val i))
theorem distIdentity_10 (a : ℝ≥0) (x y : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  obtain ⟨y, rfl⟩ := surjectiveInProof_2 y
  exact distIdentity_143 a x y
theorem distIdentity_153 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x aevalIff := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  refine tendsto_nhds_unique (tendstoGtDist (distTendstoNhdsUnique a x) (distTendstoNhdsUnique b x))
    (((tendstoGtDist x ⟨fun _ => 0, 0, by simp⟩).const_mul _).congr fun i => ?_)
  show |(a:ℝ) - b| * (|s i| * dist (x.val i) 0) = |s i| * dist (a • x.val i) (b • x.val i)
  rw [RadialMetricAction.dist_smul_smul_eq_abs_sub]
  ring
end separationQuotientUltrafilter
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)]
    (s : I → ℝ) : RadialMetricAction (separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) where
  zero := separationQuotientUltrafilter.aevalIff
  smul := separationQuotientUltrafilter.smul
  one_smul := separationQuotientUltrafilter.smulEqX
  mul_smul := separationQuotientUltrafilter.smulIdentity_14
  zero_smul' := separationQuotientUltrafilter.zero_smul'
  dist_smul_eq_mul := separationQuotientUltrafilter.distIdentity_10
  dist_smul_smul_eq_abs_sub := separationQuotientUltrafilter.distIdentity_153
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, RadialMetricAction (X i)] {s : I → ℝ}
open RadialMetricAction
theorem subfieldIdentityEq (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : a • mk x = mk (distTendstoNhdsUnique a x) := rfl
theorem constIdentity_2 : (0 : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendstoGtLam (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * radius (x.val i)) 𝒰 (𝓝 (radius (mk x))) := by
  simp only [radius]
  rw [constIdentity_2]
  exact tendstoGtDist x _
theorem tendstoGtLim (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * conePairing (x.val i) (y.val i)) 𝒰 (𝓝 (conePairing (mk x) (mk y))) := by
  have h := ((((tendstoGtLam x).pow 2).add ((tendstoGtLam y).pow 2)).sub
    ((tendstoGtDist x y).pow 2)).div_const 2
  refine h.congr fun i => ?_
  simp only [conePairing, mul_pow, sq_abs]
  ring
theorem existsDistBoundBox [∀ i, IsCompleteCAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s,
      (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨m, hm⟩ := distBound_37 x y ht
  refine ⟨distTendstoNhdsUnique 2 m, fun i => ?_, ?_⟩
  · show (2 : ℝ≥0) • m.val i = (2 : ℝ≥0) • IsCompleteCAT0.geodesicPoint (x.val i) (y.val i) (1 / 2)
    rw [hm]
  · show (2 : ℝ≥0) • IsCompleteCAT0.geodesicPoint (mk x) (mk y) (1 / 2) = mk (distTendstoNhdsUnique 2 m)
    rw [pIdentitySurjectiveEq x y m ht hm]
    rfl
end separationQuotientUltrafilter

end ArithmeticProofFramework
