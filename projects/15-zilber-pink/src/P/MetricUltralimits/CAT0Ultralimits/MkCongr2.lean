module

public import P.MetricUltralimits.CAT0Ultralimits.SeparationQuotientMetricSpace
public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
import P.MetricUltralimits.CAT0Ultralimits.ToCompleteSpaceCompleteSpace

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, IsCompleteCAT0 (X i)] (o : ∀ i, X i) (s : I → ℝ) : IsCompleteCAT0 (separationQuotientUltrafilter 𝒰 X o s) :=
  SurjectiveMkSeparationQuotientTheory.toCompleteSpaceCompleteSpace
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem injectiveEqIsPushout (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hf' : ∀ᶠ i in (𝒰 : Filter I), ∀ a b,
      |s i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b) :=
    Eventually.of_forall fun i a b => by
      calc |s i| * dist (f i a) (f i b) ≤ |s i| * (K * dist a b) :=
            mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)
        _ = K * (|s i| * dist a b) := by ring
  obtain ⟨F, hF, -, hmkImpl⟩ := SurjectiveMkSeparationQuotientTheory.lipschitzWithIdentity f K hf' ho
  exact ⟨F, hF, fun x y hxy => hmkImpl x y (Eventually.of_forall hxy)⟩
theorem pIdentitySurjectiveEq [∀ i, IsCompleteCAT0 (X i)] (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = IsCompleteCAT0.geodesicPoint (x.val i) (y.val i) t) :
    IsCompleteCAT0.geodesicPoint (mk x) (mk y) t = mk z :=
  (SurjectiveMkSeparationQuotientTheory.pIdentity_9 ht fun p => SurjectiveMkSeparationQuotientTheory.distBound_106 x y z ht h p).symm
theorem surjectiveInProof_2 : Function.Surjective (mk : UltrafilterMetricSpaceBddData 𝒰 X o s → separationQuotientUltrafilter 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendstoGtDist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) :=
  SurjectiveMkSeparationQuotientTheory.tendstoGtDist x y
theorem mk_eq_mkImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) :=
  SurjectiveMkSeparationQuotientTheory.mk_eq_mkImpl
theorem mk_congrImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  SurjectiveMkSeparationQuotientTheory.mk_congrImpl h
theorem lipschitzWithIdentity {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) → F (mk x) = mk y :=
  SurjectiveMkSeparationQuotientTheory.lipschitzWithIdentity f K hf ho
theorem distBound_37 [∀ i, IsCompleteCAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = IsCompleteCAT0.geodesicPoint (x.val i) (y.val i) t :=
  SurjectiveMkSeparationQuotientTheory.distBound_37 x y ht
end separationQuotientUltrafilter

end ArithmeticProofFramework
