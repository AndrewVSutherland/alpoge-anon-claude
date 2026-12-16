module
public import P.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas
public import P.Framework.GaussianModels.StepRankIntegrals.ApproxDivLeDivRight
import P.Framework.GaussianModels.StepRankIntegrals.SetoidComap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PartitionPath
variable {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (k : ℕ)
set_option linter.unusedVariables false in
theorem pullSubmoduleCard (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) : (x.pull k).IsNonnegativeFiltration ∧ (x.pull k).IsFiltrationOn (MixedAlphabetIndex.submoduleCard_2 k I) :=
  ClassDefReducibilityWarnTheory.pullSubmoduleCard k h
theorem disjointSubmoduleCard (h : Disjoint I I') (k' : ℕ) : Disjoint (MixedAlphabetIndex.submoduleCard_2 k I) (MixedAlphabetIndex.submoduleCard_2 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := ClassDefReducibilityWarnTheory.submoduleCardIff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := ClassDefReducibilityWarnTheory.submoduleCardIff.1 hb'
  obtain ⟨rfl, -⟩ := ClassDefReducibilityWarnTheory.nIdentity_13 e
  exact Finset.disjoint_left.1 h hn hn'
theorem pullIdentity_5 (x x' : PartitionPath MixedAlphabetIndex) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [PartitionPath.pull, PartitionPath.add, ht]
  rfl

private theorem pullEqSetoid {x : PartitionPath MixedAlphabetIndex} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (MixedAlphabetIndex.approx k) (x t) := by
  simp only [PartitionPath.pull, not_le.2 ht, ↓reduceIte]

private theorem leOrGtPosLe {J : Finset BinaryIndex} {y z : PartitionPath BinaryIndex} (hy : y.IsNonnegativeFiltration) {s : ℝ}
    (hs : s ≤ 0) (hz : z.IsNonnegativeFiltration) (hzJ : z.IsFiltrationOn J) (t : ℝ) : y.restrict J s ≤ z.restrict J t := by
  rw [ClassDefReducibilityWarnTheory.valuationBoundIdentity_16 hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [ClassDefReducibilityWarnTheory.valuationBoundIdentity_16 hz ht]
  · exact (ClassDefReducibilityWarnTheory.supEqLeftPosEq hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem submoduleCardPull (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : OnCommonChain I x x') :
    OnCommonChain (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, hJImpl⟩ := ClassDefReducibilityWarnTheory.pullSubmoduleCard k hI
  obtain ⟨c', hJ'⟩ := ClassDefReducibilityWarnTheory.pullSubmoduleCard k hI'
  refine ⟨hJImpl, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (leOrGtPosLe c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (leOrGtPosLe c' ht c hJImpl s)
  rw [ClassDefReducibilityWarnTheory.supEqLeftPosEq hJImpl hs, ClassDefReducibilityWarnTheory.supEqLeftPosEq hJ' ht, pullEqSetoid k hs, pullEqSetoid k ht]
  have e := hc s t
  rw [ClassDefReducibilityWarnTheory.supEqLeftPosEq hI hs, ClassDefReducibilityWarnTheory.supEqLeftPosEq hI' ht] at e
  exact e.imp (fun e => ClassDefReducibilityWarnTheory.monotoneSetoid _ e) (fun e => ClassDefReducibilityWarnTheory.monotoneSetoid _ e)
theorem tendstoGtSubmoduleCard (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : OnCommonChain I x x') :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyProfilePairing I x x')) :=
  ClassDefReducibilityWarnTheory.tendstoGtSubmoduleCard hx hx' h.1 h.2.1
end PartitionPath

theorem GaussianSeedModel.cauchySeqGtPull (m : GaussianSeedModel BinaryIndex) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsNonnegativeFiltration) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := ClassDefReducibilityWarnTheory.distBound_82 m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, CoordinateAlphabet.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ MixedAlphabetIndex.submoduleCard_2 n I := ClassDefReducibilityWarnTheory.submoduleCardInclusion hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [ClassDefReducibilityWarnTheory.pullEqApprox, ClassDefReducibilityWarnTheory.pullEqApprox, dist_comm]
  refine lt_of_le_of_lt (hF (MixedAlphabetIndex.submoduleCard_2 n I) (MixedAlphabetIndex.approx k) (MixedAlphabetIndex.approx n)
    (ClassDefReducibilityWarnTheory.valuationBoundLeSetoid hJImpl) (ClassDefReducibilityWarnTheory.valuationBoundLeSetoid subset_rfl)
    ((ClassDefReducibilityWarnTheory.sizeBound_11 hn hJImpl).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem GaussianSeedModel.tendstoGtDist_9 (m : GaussianSeedModel BinaryIndex) {I : Finset MixedAlphabetIndex} {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex), (∀ k, IsRenaming (h k)) ∧
      ∀ x : PartitionPath MixedAlphabetIndex, x.IsNonnegativeFiltration → x.IsFiltrationOn I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := ClassDefReducibilityWarnTheory.equivGtSize hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := ClassDefReducibilityWarnTheory.distBound_82 m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = ClassDefReducibilityWarnTheory.setoidComap (g.symm ∘ MixedAlphabetIndex.approx k) x := rfl
  rw [e₁, ClassDefReducibilityWarnTheory.pullEqApprox, ClassDefReducibilityWarnTheory.setoidComapIdentity, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (MixedAlphabetIndex.submoduleCard_2 k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.fderivIdentity hg).2 _ _ (ClassDefReducibilityWarnTheory.valuationBoundLeSetoid subset_rfl hω)
  · exact ClassDefReducibilityWarnTheory.valuationBoundLeSetoid subset_rfl ((Renaming.fderivIdentity (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end ArithmeticProofFramework
