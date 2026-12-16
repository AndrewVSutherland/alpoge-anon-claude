module
public import P.Framework.GaussianModels.StepRankIntegrals.IsHomogeneousSubalgebraCondition
import P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory
open PartitionPath

variable {ρ κ ρ' κ' : Type}

def pullInProof_15 (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) : FilteredColumnSystem BinaryIndex ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem pullIsAdmissible [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (h : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (k : ℕ) :
    (pullInProof_15 k s).IsAdmissible PartitionPath.IsNonnegativeFiltration := And.intro (fun i => pullInProof_2 (h.1 i) k) h.2

theorem pullIdentity_24 (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    pullInProof_15 k (s.blockUpperTriangular u s') = (pullInProof_15 k s).blockUpperTriangular u (pullInProof_15 k s') := by
  simp only [pullInProof_15, FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

private theorem pullIdentity_27 (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    pullInProof_15 k (s.directSum s') = (pullInProof_15 k s).directSum (pullInProof_15 k s') := pullIdentity_24 k s 0 s'

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : GaussianSeedModel BinaryIndex}
  {f : ColumnFunctional BinaryIndex} {f' : ColumnFunctional MixedAlphabetIndex}

theorem distBound_230 (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v)
    {x x' : κ → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration) (hx' : ∀ i, (x' i).IsNonnegativeFiltration) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key : ∀ y y' : κ → PartitionPath BinaryIndex, (∀ i, (y i).IsNonnegativeFiltration) → (∀ i, (y' i).IsNonnegativeFiltration) →
      f ⟨v, y, β⟩ - f ⟨v, y', β⟩ ≤ ∑ i, dist (m.F (y i)) (m.F (y' i)) := fun y y' hy hy' =>
    (BGtIsAdmissibleSubData.coordLeWithZero leTopImpMap m.uniformMordellCountSharpIffRoot hf ⟨v, y, β⟩ y' (And.intro hy hvImpl) hy').trans
      (Finset.sum_le_sum fun i _ => m.rep.subLeNorm leTopImpMap m.uniformMordellCountSharpIffRoot (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

structure TendstoIsAdmissibleTendstoLimData (f : ColumnFunctional BinaryIndex) (f' : ColumnFunctional MixedAlphabetIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsNonnegativeFiltration →
    Tendsto (fun k => f (pullInProof_15 k s)) atTop (𝓝 (f' s))

def limUnderAtTop_5 (f : ColumnFunctional BinaryIndex) : ColumnFunctional MixedAlphabetIndex := fun s => limUnder atTop fun k => f (pullInProof_15 k s)

theorem tendstoCauchySeq (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) : TendstoIsAdmissibleTendstoLimData f (limUnderAtTop_5 f) := by
  refine ⟨fun s hs => ?_⟩
  have hC : CauchySeq fun k => f (pullInProof_15 k s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => ∑ i, dist (m.F ((s.x i).pull p.1)) (m.F ((s.x i).pull p.2))) (fun p => ?_) ?_
    · exact distBound_230 hf hs.2 (fun i => pullInProof_2 (hs.1 i) p.1) (fun i => pullInProof_2 (hs.1 i) p.2) s.β
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((tendstoGtPull m (hs.1 i)).comp tendsto_fst).dist ((tendstoGtPull m (hs.1 i)).comp tendsto_snd)
  exact hC.tendsto_limUnder

theorem tendstoTendstoIffDistTendstoZero (m : GaussianSeedModel BinaryIndex) : TendstoIsAdmissibleTendstoLimData (integratedColumnRank m.F) (integratedColumnRank (limUnderAtTop_4 m)) := by
  refine ⟨fun s hs => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F ((s.x i).pull k)) (limUnderAtTop_4 m (s.x i))) (fun k => ?_) ?_⟩
  · rw [Real.dist_eq, diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
    exact subLeDist_8 m.mass hs.2 _ _ _
  · simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendstoGtPull m (hs.1 i)).dist (tendsto_const_nhds (x := limUnderAtTop_4 m (s.x i)))

namespace TendstoIsAdmissibleTendstoLimData
variable (lim : TendstoIsAdmissibleTendstoLimData f f')
include lim

theorem eq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hs' : s'.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (h : ∀ k, f (pullInProof_15 k s) = f (pullInProof_15 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hs' : s'.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (h : ∀ k, f (pullInProof_15 k s) ≤ f (pullInProof_15 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

private theorem finitePlaceMaximalIdealInjEq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ k, f (pullInProof_15 k s) = u k) : f' s = a :=
  tendsto_nhds_unique (lim.tendsto s hs) (hu.congr fun k => (h k).symm)

theorem move (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (g : Equiv.Perm (SampleSpace MixedAlphabetIndex))
    (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hg : IsRenaming g) : f' (s.mapLabels (PartitionPath.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := equivGtPull m hs.1 hg
  have hs' : (s.mapLabels (PartitionPath.move g)).IsAdmissible PartitionPath.IsNonnegativeFiltration := And.intro (fun i => (happ i).chain) hs.2
  refine tendsto_nhds_unique (lim.tendsto _ hs') ((lim.tendsto s hs).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F (((s.x i).pull k).move (h k))) (m.F (((s.x i).move g).pull k))) (fun k => ?_) ?_
  · rw [← hf.bGt.move (pullInProof_15 k s) (h k) (pullIsAdmissible hs k) (hh k)]
    exact distBound_230 hf hs.2 (fun i => leTopImpMap.move (pullInProof_2 (hs.1 i) k) (hh k))
      (fun i => pullInProof_2 (happ i).chain k) s.β
  · simpa using tendsto_finsetSum Finset.univ fun i _ => (happ i).tendsto.dist (tendstoGtPull m (happ i).chain)

theorem bGt (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f' where
  add s s' hs hs' := lim.finitePlaceMaximalIdealInjEq (FilteredColumnSystem.IsAdmissible.mprInProof hs hs') ((lim.tendsto s hs).add (lim.tendsto s' hs')) fun k => by
    rw [pullIdentity_27]
    exact hf.bGt.add _ _ (pullIsAdmissible hs k) (pullIsAdmissible hs' k)
  diag x β hx := lim.finitePlaceMaximalIdealInjEq (FilteredColumnSystem.isAdmissibleInProof hx β) tendsto_const_nhds fun k =>
    hf.bGt.diag (fun j => (x j).pull k) β fun j => pullInProof_2 (hx j) k
  mono s s' p p' q hs hs' e e' hvImpl hq := lim.le hs' hs fun k =>
    hf.bGt.mono (pullInProof_15 k s) (pullInProof_15 k s') p p' q (pullIsAdmissible hs k) (pullIsAdmissible hs' k) e e' hvImpl
      fun i i' hi => ⟨congrArg (PartitionPath.pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := lim.le (FilteredColumnSystem.IsAdmissible.mprInProof hs hs') hb fun k => by
    rw [pullIdentity_27, pullIdentity_24]
    exact hf.bGt.triangular _ u _ (pullIsAdmissible hs k) (pullIsAdmissible hs' k) (by rw [← pullIdentity_24]; exact pullIsAdmissible hb k)
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' hcovInProof hd := by
    have hs' : (s.mapLabels fun x => x.add x').IsAdmissible PartitionPath.IsNonnegativeFiltration :=
      And.intro (fun i => leTopImpMap.add (hs.1 i) hx' (on i) hcovInProof hd) hs.2
    refine lim.eq hs' hs fun k => ?_
    have e : pullInProof_15 k (s.mapLabels fun x => x.add x') = (pullInProof_15 k s).mapLabels fun y => y.add (x'.pull k) := by
      simp only [pullInProof_15, FilteredColumnSystem.mapLabels, PartitionPath.pullIdentity_5]
    rw [e]
    exact hf.bGt.context (pullInProof_15 k s) (MixedAlphabetIndex.submoduleCard_2 k I) (MixedAlphabetIndex.submoduleCard_2 k I') (x'.pull k) (pullIsAdmissible hs k)
      (fun i => (PartitionPath.pullSubmoduleCard k (hs.1 i) (on i)).2) (pullInProof_2 hx' k) (PartitionPath.pullSubmoduleCard k hx' hcovInProof).2
      (PartitionPath.disjointSubmoduleCard k hd k)
  raise s c hs := lim.finitePlaceMaximalIdealInjEq (s := s.withShifts fun i => s.β i + c) hs ((lim.tendsto s hs).add_const _) fun k =>
    hf.bGt.raise (pullInProof_15 k s) c (pullIsAdmissible hs k)
end TendstoIsAdmissibleTendstoLimData

theorem limPrimeGt (m : GaussianSeedModel BinaryIndex) : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank (limUnderAtTop_4 m)) fun ℓ => limUnderAtTop_5 (m.Δ ℓ) :=
  have lim := tendstoTendstoIffDistTendstoZero m
  have primeInProof_34 : ∀ ℓ : ℕ, ℓ.Prime → TendstoIsAdmissibleTendstoLimData (m.Δ ℓ) (limUnderAtTop_5 (m.Δ ℓ)) :=
    fun _ hℓ => tendstoCauchySeq (m.uniformMordellCountSharpIffRoot.letIBGt hℓ)
  { columnFunctionalAxioms := fun ℓ hℓ => (primeInProof_34 ℓ hℓ).bGt (m.uniformMordellCountSharpIffRoot.letIBGt hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (primeInProof_34 ℓ hℓ).eq hs' hs fun k =>
      m.primeDefectAxioms.prime ℓ hℓ _ i (pullIsAdmissible hs k) (pullIsAdmissible hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((primeInProof_34 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.primeDefectAxioms.le ℓ hℓ _ (pullIsAdmissible hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, cardBound_3, dimInProof⟩ := sumBound_28 atTop s.v s.β
        (fun k β => integratedColumnRank m.F (pullInProof_15 k (s.withShifts β))) (fun β => integratedColumnRank (limUnderAtTop_4 m) (s.withShifts β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank m.F (pullInProof_15 k s) - m.Δ ℓ (pullInProof_15 k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank (limUnderAtTop_4 m) s - limUnderAtTop_5 (m.Δ ℓ) s)) (fun β => lim.tendsto (s.withShifts β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((primeInProof_34 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.primeDefectAxioms.star _ (pullIsAdmissible hs k) P hP)
      exact ⟨sh, w, share, cardBound_3, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩ }

end ArithmeticProofFramework.CongrDistLimUnderTheory
