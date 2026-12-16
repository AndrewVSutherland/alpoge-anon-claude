module

public import P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
open PartitionPath
set_option linter.unusedSectionVars false

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : FilteredColumnSystem N ρ κ) : FilteredColumnSystem N ρ κ := s.mapLabels (lift ϱ I)

theorem injEqTrueAndEq (ϱ : ℝ) (s : FilteredColumnSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') :
    up ϱ I (s.blockUpperTriangular u s') = (up ϱ I s).blockUpperTriangular u (up ϱ I s') := by
  exact congrArg (FilteredColumnSystem.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem liftIdentity_11 (ϱ : ℝ) (x x' : PartitionPath N) (ϑ : ℝ) :
    up ϱ I (FilteredColumnSystem.twoColumnTest x x' ϑ) = FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (FilteredColumnSystem.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem subringInProof_65 {s : FilteredColumnSystem N ρ κ} (h : s.IsSupportedOn I) (le : I ⊆ I') : s.IsSupportedOn I' :=
  fun i => (h i).elimConditionMonoFinite le
theorem subringInProof_266 {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsSupportedOn I) (h' : s'.IsSupportedOn I)
    (u : Matrix ρ κ' ℤ) :
    (s.blockUpperTriangular u s').IsSupportedOn I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem existsElimInrSubring_2 {x x' : PartitionPath N} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).IsSupportedOn I := by
  rintro (_ | _)
  exacts [h, h']
theorem isAdmissibleInProof_5 {Q : PartitionPath N → Prop} {x x' : PartitionPath N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'}

theorem existsElimInrSubring (hs : s.IsAdmissible IsFinitelySupportedFiltration) : ∃ I, s.IsSupportedOn I :=
  PartitionPath.polynomialNeNum s.x hs.1
theorem existsSubring_10 (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) : ∃ I, s.IsSupportedOn I ∧ s'.IsSupportedOn I := by
  obtain ⟨I, h⟩ := existsElimInrSubring hs
  obtain ⟨J, h'⟩ := existsElimInrSubring hs'
  exact ⟨I ∪ J, subringInProof_65 h Finset.subset_union_left, subringInProof_65 h' Finset.subset_union_right⟩
theorem linearIndependentGtField (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).IsAdmissible PartitionPath.IsNonnegativeFiltration :=
  (Filter.eventually_all.2 fun i => (on i).atTopLift).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : ColumnFunctional N}

theorem unionIdentity_16 (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I)
    {x' : PartitionPath N} (hcovInProof : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapLabels fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [linearIndependentGtField hs on, hcovInProof.atTopLift, eventually_ge_atTop 0]
    with ϱ hvImpl hc hLamBound_3
  exact (congrArg (fun x => f (FilteredColumnSystem.mk s.v x s.β)) (funext fun i => liftIdentity_9 (on i) hcovInProof hd hLamBound_3)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') hvImpl (fun i => (on i).lift hLamBound_3) hc (hcovInProof.lift hLamBound_3) hd)

private theorem unionIdentity_22 (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := unionIdentity_16 hf hs on (aevalIff_6 (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [FilteredColumnSystem.mapLabels, aevalIffEqX] using h
theorem atTopInProof_24 (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I)
    (hcovInProof : s.IsSupportedOn I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [unionIdentity_22 hf hs on I', unionIdentity_22 hf hs hcovInProof I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure FilterTendstoIsAdmissibleValidData (l : Filter ℝ) (f f' : ColumnFunctional N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} {I : Finset N},
    s.IsAdmissible IsFinitelySupportedFiltration → s.IsSupportedOn I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def limUnderEpsilon (l : Filter ℝ) (f : ColumnFunctional N) : ColumnFunctional N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.IsSupportedOn) s)

variable {l : Filter ℝ}

theorem tendstoEpsilonSpec (hl : l ≤ atTop) (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} {I : Finset N},
      s.IsAdmissible IsFinitelySupportedFiltration → s.IsSupportedOn I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    FilterTendstoIsAdmissibleValidData l f (limUnderEpsilon l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold limUnderEpsilon
  rw [ha.limUnder_eq]
  exact ha.congr' ((atTopInProof_24 hf hs hε on).filter_mono hl)
namespace FilterTendstoIsAdmissibleValidData
variable [l.NeBot] (lim : FilterTendstoIsAdmissibleValidData l f f') (hl : l ≤ atTop)
include lim hl

private theorem aIdentity_73 (hs : s.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s'.IsSupportedOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.aIdentity_73 hl hs on (lim.tendsto hs' hcovInProof) h
theorem le (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible IsFinitelySupportedFiltration) (on : s.IsSupportedOn I) (hcovInProof : s'.IsSupportedOn I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' hcovInProof) (h.filter_mono hl)
theorem move (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) (s : FilteredColumnSystem N ρ κ) (g : Equiv.Perm (SampleSpace N))
    (hs : s.IsAdmissible IsFinitelySupportedFiltration)
    (hg : IsRenaming g) : f' (s.mapLabels (PartitionPath.move g)) = f' s := by
  obtain ⟨J, hJImpl⟩ := hg
  obtain ⟨I, hI⟩ := existsElimInrSubring hs
  have hK : Renaming g (I ∪ J) := hJImpl.mono Finset.subset_union_right
  have on : s.IsSupportedOn (I ∪ J) := subringInProof_65 hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, hJImpl⟩, hs.2⟩ hs
    (fun i => (on i).move hK.valuationBoundIdentity.1 hK.valuationBoundIdentity.2) on ?_
  filter_upwards [linearIndependentGtField hs on] with ϱ hvImpl
  exact (congrArg (fun x => f (FilteredColumnSystem.mk s.v x s.β))
    (funext fun i => (liftEqMove hK ϱ (s.x i)).symm)).trans
    (hf.move _ g hvImpl ⟨_, hK⟩)
theorem bGt (hf : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f) : ColumnFunctionalAxioms IsFinitelySupportedFiltration f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' hvImpl hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ hcovInProof hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, hcovInProof⟩ := existsSubring_10 hs hs'
    refine lim.aIdentity_73 hl (hs.mprInProof hs') (subringInProof_266 on hcovInProof 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' hcovInProof)) ?_
    filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' hcovInProof] with ϱ hvImpl hv'
    rw [FilteredColumnSystem.directSum, injEqTrueAndEq]
    exact hf.add _ _ hvImpl hv'
  · have hs := FilteredColumnSystem.isAdmissibleInProof hx β
    obtain ⟨I, on⟩ := existsElimInrSubring hs
    refine lim.aIdentity_73 hl hs on tendsto_const_nhds ?_
    filter_upwards [linearIndependentGtField hs on] with ϱ hvImpl
    exact hf.diag (fun j => (x j).lift ϱ I) β hvImpl.1
  · obtain ⟨I, on, hcovInProof⟩ := existsSubring_10 hs hs'
    refine lim.le hl hs' hs hcovInProof on ?_
    filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' hcovInProof] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' hvImpl fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, hcovInProof⟩ := existsSubring_10 hs hs'
    refine lim.le hl (hs.mprInProof hs') hb (subringInProof_266 on hcovInProof 0) (subringInProof_266 on hcovInProof u) ?_
    filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' hcovInProof,
      linearIndependentGtField hb (subringInProof_266 on hcovInProof u)] with ϱ h₁ h₂ h₃
    simp only [FilteredColumnSystem.directSum, injEqTrueAndEq] at *
    exact hf.triangular _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add hcovInProof hd⟩, hs.2⟩ hs (fun i => (on i).add hcovInProof hd) on
      (unionIdentity_16 hf hs on hcovInProof hd)
  · obtain ⟨I, on⟩ := existsElimInrSubring hs
    refine lim.aIdentity_73 hl (s := s.withShifts fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [linearIndependentGtField hs on] with ϱ hvImpl
    exact hf.raise _ c hvImpl
theorem limHsEq [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : FilteredColumnSystem N ρ κ, s.IsAdmissible PartitionPath.IsNonnegativeFiltration → (s.scaleAndShiftColumn i q c).IsAdmissible PartitionPath.IsNonnegativeFiltration →
      f (s.scaleAndShiftColumn i q c) = f s)
    (hs : s.IsAdmissible IsFinitelySupportedFiltration) (hs' : (s.scaleAndShiftColumn i q c).IsAdmissible IsFinitelySupportedFiltration) : f' (s.scaleAndShiftColumn i q c) = f' s := by
  obtain ⟨I, on⟩ := existsElimInrSubring hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [linearIndependentGtField hs on, linearIndependentGtField hs' on] with ϱ hvImpl hv'
  exact hf _ hvImpl hv'
theorem letIInProof {Δ Δ' : ℕ → ColumnFunctional N} (h : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration f Δ)
    (primeInProof_34 : ∀ ℓ : ℕ, ℓ.Prime → FilterTendstoIsAdmissibleValidData l (Δ ℓ) (Δ' ℓ)) : PrimeDefectAxioms IsFinitelySupportedFiltration f' Δ' := by
  refine ⟨fun ℓ hℓ => (primeInProof_34 ℓ hℓ).bGt hl (h.columnFunctionalAxioms ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (primeInProof_34 ℓ hℓ).limHsEq hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := existsElimInrSubring hs
    refine le_of_tendsto_of_tendsto ((primeInProof_34 ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((linearIndependentGtField hs on).mono fun ϱ hvImpl => h.le ℓ hℓ _ hvImpl).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := existsElimInrSubring hs
  obtain ⟨sh, hsh⟩ := (((linearIndependentGtField hs on).filter_mono hl).mono fun ϱ hvImpl =>
    h.star _ hvImpl P hP ε hε).choice
  obtain ⟨w, hw⟩ := hsh.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hw := hw.filter_mono hU
  have hp := hw.mono fun _ h => h.2.1
  obtain ⟨W, -, hW⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map w)
      (hw.mono fun _ h j _ i _ =>
      ⟨h.2.1.nonneg j i, (Finset.single_le_sum (fun k _ => h.2.1.nonneg j k)
        (Finset.mem_univ i)).trans_eq (h.2.1.row j)⟩)
  have e : ∀ j i, Tendsto (fun ϱ => w ϱ j i) U (𝓝 (W j i)) := fun j i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW j) i
  have hc : Continuous fun w : ρ → κ → ℝ => logWeightPlusEntropy s.v w := by
    unfold logWeightPlusEntropy
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i hvImpl =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i hvImpl), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((primeInProof_34 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.withShifts β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end FilterTendstoIsAdmissibleValidData

end ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
