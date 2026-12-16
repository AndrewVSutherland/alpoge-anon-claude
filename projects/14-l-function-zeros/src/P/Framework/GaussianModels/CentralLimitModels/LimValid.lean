module
public import P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace PosMoveAddData
variable (W : PosMoveAddData) {ρ κ ρ' κ' : Type}

theorem matrixInProof_402 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (W.matrixInProof_44 x).IsFinitelySupportedFiltration :=
  Exists.elim h fun _ hI => ⟨_, W.matrixBiUnion hI⟩

theorem matrixIsAdmissible [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (h : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    (s.mapLabels W.matrixInProof_44).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
  ⟨fun i => W.matrixInProof_402 (h.1 i), h.2⟩

theorem matrixIdentity_849 (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    (s.blockUpperTriangular u s').mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).blockUpperTriangular u (s'.mapLabels W.matrixInProof_44) := by
  unfold FilteredColumnSystem.blockUpperTriangular FilteredColumnSystem.mapLabels
  congr 1
  funext i
  cases i <;> rfl

private theorem matrixIdentity_413 (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    (s.directSum s').mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).directSum (s'.mapLabels W.matrixInProof_44) :=
  W.matrixIdentity_849 s 0 s'

theorem matrixIdentity_351 (x x' : PartitionPath MixedAlphabetIndex) (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).mapLabels W.matrixInProof_44 = FilteredColumnSystem.twoColumnTest (W.matrixInProof_44 x) (W.matrixInProof_44 x') ϑ := by
  unfold FilteredColumnSystem.twoColumnTest FilteredColumnSystem.mapLabels
  congr 1
  funext b
  cases b <;> rfl

theorem evalIffEqMatrix (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.evalIff ξ).mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).evalIff ξ := by
  unfold FilteredColumnSystem.evalIff FilteredColumnSystem.mapLabels
  congr 1
  funext i
  exact W.matrixIdentity_210 hξ _

theorem moveEqMatrix [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : IsRenaming g) : ∃ g', IsRenaming g' ∧
      (s.mapLabels (PartitionPath.move g)).mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).mapLabels (PartitionPath.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := PartitionPath.polynomialNeNum s.x hs.1
  obtain ⟨g', hg', e⟩ := W.zModIdentity_3 (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold FilteredColumnSystem.mapLabels
  congr 1
  funext i
  exact e _ ((hI₁ i).elimConditionMonoFinite Finset.subset_union_right)

theorem matrixIdentity_743 {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {I I' : Finset MixedAlphabetIndex} {x' : PartitionPath MixedAlphabetIndex} (hs : s.IsSupportedOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    (s.mapLabels fun x => x.add x').mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).mapLabels fun x => x.add (W.matrixInProof_44 x') := by
  unfold FilteredColumnSystem.mapLabels
  congr 1
  funext i
  exact W.matrixIdentity_224 (hs i) hx' hd
end PosMoveAddData

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath MixedAlphabetIndex → Prop}

private theorem isAdmissibleInProof_3 {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) :
    (s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem isAdmissibleInProof {x : ρ → PartitionPath MixedAlphabetIndex} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (FilteredColumnSystem.identitySystem x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem evalIff_49 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).IsFinitelySupportedFiltration :=
  Exists.elim h fun _ hI => ⟨_, hI.evalIff hξ⟩

structure FilterTendstoIsAdmissibleLimData {I : Type*} (l : Filter I) (W : I → PosMoveAddData) (f f' : ColumnFunctional MixedAlphabetIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration →
    Tendsto (fun i => f (s.mapLabels (W i).matrixInProof_44)) l (𝓝 (f' s))

namespace FilterTendstoIsAdmissibleLimData
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → PosMoveAddData} {f f' : ColumnFunctional MixedAlphabetIndex} (lim : FilterTendstoIsAdmissibleLimData l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    (h : ∀ i, f (s.mapLabels (W i).matrixInProof_44) = f (s'.mapLabels (W i).matrixInProof_44)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    (h : ∀ i, f (s.mapLabels (W i).matrixInProof_44) ≤ f (s'.mapLabels (W i).matrixInProof_44)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem bGt (h : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f) : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (isAdmissibleInProof_3 hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [PosMoveAddData.matrixIdentity_413, h.add _ _ ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (isAdmissibleInProof hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).matrixInProof_44 (x j)) β fun j => (W i).matrixInProof_402 (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p hvImpl hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs') hpp hp'p hvImpl
      fun a b hq => ⟨congrArg (W i).matrixInProof_44 (hx a b hq).1, (hx a b hq).2⟩
  triangular s u s' hs hs' hb := by
    refine lim.le (isAdmissibleInProof_3 hs hs') hb fun i => ?_
    have hb' := (W i).matrixIsAdmissible hb
    rw [PosMoveAddData.matrixIdentity_849] at hb'
    rw [PosMoveAddData.matrixIdentity_413, PosMoveAddData.matrixIdentity_849]
    exact h.triangular _ u _ ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs') hb'
  move s g hs hg := by
    have hvImpl : (s.mapLabels (PartitionPath.move g)).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq hvImpl hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).moveEqMatrix hs hg
    rw [e]
    exact h.move _ g' ((W i).matrixIsAdmissible hs) hg'
  context s I I' x' hs hsIImpl hx' hIccEqHx hd := by
    have hvImpl : (s.mapLabels fun x => x.add x').IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
      ⟨fun i => ⟨_, (hsIImpl i).add hIccEqHx hd⟩, hs.2⟩
    refine lim.eq hvImpl hs fun i => ?_
    rw [(W i).matrixIdentity_743 hsIImpl hIccEqHx hd]
    exact h.context _ _ _ _ ((W i).matrixIsAdmissible hs) (fun j => (W i).matrixBiUnion (hsIImpl j)) ((W i).matrixInProof_402 hx')
      ((W i).matrixBiUnion hIccEqHx) ((W i).disjointInProof_4 hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.withShifts fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).matrixIsAdmissible hs)).symm)

theorem evalIff {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f Δ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : f' (s.evalIff ξ) = ξ * f' s := by
  have hvImpl : (s.evalIff ξ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := ⟨fun i => evalIff_49 (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ hvImpl) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).evalIffEqMatrix s hξ]
  exact (h.scale _ ξ hξ ((W i).matrixIsAdmissible hs)).symm

theorem convexOnGt {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f Δ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ConvexOn ℝ Set.univ fun β => f' (s.withShifts β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.withShifts γ).mapLabels (W i).matrixInProof_44)) l (𝓝 (f' (s.withShifts γ))) :=
    fun γ => lim.tendsto (s.withShifts γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).matrixIsAdmissible hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem letIInProof {Δ Δ' : ℕ → ColumnFunctional MixedAlphabetIndex} (h : PrimeDefectAxioms PartitionPath.IsFinitelySupportedFiltration f Δ)
    (primeInProof_34 : ∀ ℓ : ℕ, ℓ.Prime → FilterTendstoIsAdmissibleLimData l W (Δ ℓ) (Δ' ℓ)) : PrimeDefectAxioms PartitionPath.IsFinitelySupportedFiltration f' Δ' where
  columnFunctionalAxioms ℓ hℓ := (primeInProof_34 ℓ hℓ).bGt (h.columnFunctionalAxioms ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (primeInProof_34 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((primeInProof_34 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).matrixIsAdmissible hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, cardBound_3, dimInProof⟩ := sumBound_28 l s.v s.β
      (fun i β => f ((s.withShifts β).mapLabels (W i).matrixInProof_44)) (fun β => f' (s.withShifts β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.mapLabels (W i).matrixInProof_44) - Δ ℓ (s.mapLabels (W i).matrixInProof_44)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((primeInProof_34 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).matrixIsAdmissible hs) P hP)
    exact ⟨sh, w, share, cardBound_3, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩
end FilterTendstoIsAdmissibleLimData

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem matrixLeC_2 {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ∃ C, ∀ W : PosMoveAddData, P.J (s.mapLabels W.matrixInProof_44) ≤ C := by
  have z : (PartitionPath.zero : PartitionPath MixedAlphabetIndex).IsFinitelySupportedFiltration := ⟨∅, PartitionPath.aevalIff_6⟩
  refine ⟨jd s.v (fun _ => P.F PartitionPath.zero) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.matrixInProof_44 (s.x i)).IsFinitelySupportedFiltration := fun i => W.matrixInProof_402 (hs.1 i)
  have hd : ∀ i, dist (P.F (W.matrixInProof_44 (s.x i))) (P.F PartitionPath.zero) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.distEqValuationBound aevalIffImpMap P.model (hx i) z hI.aevalIff_18, hI.valuationBoundEqNorm, W.matrixEqNorm (hs.1 i)]
  rw [← P.rep.deg _ (W.matrixIsAdmissible hs), diteEqLeftOfFintypeGt]
  show jd s.v (fun i => P.F (W.matrixInProof_44 (s.x i))) s.β ≤ _
  have e := subLeDist_8 P.rep.mass hs.2 (fun i => P.F (W.matrixInProof_44 (s.x i))) (fun _ => P.F PartitionPath.zero) s.β
  simp only [hd] at e
  linarith [le_abs_self (jd s.v (fun i => P.F (W.matrixInProof_44 (s.x i))) s.β - jd s.v (fun _ => P.F PartitionPath.zero) s.β)]

theorem matrixLeC_3 {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {s : FilteredColumnSystem MixedAlphabetIndex ρ κ}
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : ∃ C, ∀ W : PosMoveAddData, |f (s.mapLabels W.matrixInProof_44)| ≤ C := by
  obtain ⟨C, hC⟩ := P.matrixLeC_2 hs
  choose c hc using hs.2
  have low : ∀ W : PosMoveAddData, ∑ j, s.β (c j) ≤ f (s.mapLabels W.matrixInProof_44) := fun W => by
    classical
    have hx : ∀ j, (W.matrixInProof_44 (s.x (c j))).IsFinitelySupportedFiltration := fun j => W.matrixInProof_402 (hs.1 (c j))
    refine (hf.bGt.diag (fun j => W.matrixInProof_44 (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.bGt.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.matrixIsAdmissible hs)
      (isAdmissibleInProof hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [FilteredColumnSystem.identitySystem, FilteredColumnSystem.mapLabels, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra hNeInProof
        exact hq (by simp [hNeInProof])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.matrixIsAdmissible hs)).trans ((hC W).trans (le_max_left _ _))

theorem matrixGt_25 {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → PosMoveAddData) : FilterTendstoIsAdmissibleLimData 𝒰 W f fun s => ultralimit 𝒰 fun i => f (s.mapLabels (W i).matrixInProof_44) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.matrixLeC_3 hf hs
    exact tendstoTendstoGt 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end RepresentedGaussianModel

end ArithmeticProofFramework
