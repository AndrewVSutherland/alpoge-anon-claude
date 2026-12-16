module
public import P.Framework.GaussianModels.StepRankIntegrals.ValidValid

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
open PartitionPath RadialMetricAction

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : FilteredColumnSystem N ρ κ}

theorem meanRepLe (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (on : s.IsSupportedOn I) (η : ℝ≥0) :
    integratedColumnRank m.F (up η I s) ≤ integratedColumnRank m.F s := by
  rw [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]
  simp only [up, FilteredColumnSystem.mapLabels, fun i => m.liftEqValuationBound (hs.1 i) (on i) η]
  refine (cardBound_27 m.mass hs.2 _ _ _).trans_eq ?_
  simp [L2Filtration.mulIdentity_2, (m.rep.addEqRange leTopImpMap m.uniformMordellCountSharpIffRoot (iteEqLeftEvalIff (I := I) le_rfl)).1]

structure ChainLiftValidData (realInProof_75 : ℝ) (I : Finset N) {κ : Type} (x : κ → PartitionPath N) : Prop where
  nonneg : 0 ≤ realInProof_75
  on : ∀ i, (x i).IsFiltrationOn I
  chain : ∀ ϱ, realInProof_75 ≤ ϱ → ∀ i, ((x i).lift ϱ I).IsNonnegativeFiltration

theorem existsEventuallyAtTopEventuallyGeAt {κ : Type} [Finite κ] {x : κ → PartitionPath N} (on : ∀ i, (x i).IsFiltrationOn I) :
    ∃ realInProof_75, ChainLiftValidData realInProof_75 I x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i => (on i).atTopLift)
  exact ⟨max a 0, le_max_right _ _, on, fun ϱ hLamBound_3 => ha ϱ ((le_max_left _ _).trans hLamBound_3)⟩

theorem antitoneOnGtIci {realInProof_75 : ℝ} (h : ChainLiftValidData realInProof_75 I s.x) (hvImpl : GaussianRealCondition s.v) :
    AntitoneOn (fun ϱ => integratedColumnRank m.F (up ϱ I s)) (Set.Ici realInProof_75) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp only [up, FilteredColumnSystem.mapLabels, (h.on _).liftIdentity_10, Real.coe_toNNReal _ (sub_nonneg.2 hab),
      add_sub_cancel]
  simp only [hb]
  exact meanRepLe m (s := up a I s) ⟨h.chain a ha, hvImpl⟩
    (fun i => (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : ColumnFunctional N}

theorem existsAevalAevalRoots (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {realInProof_75 : ℝ} (h : ChainLiftValidData realInProof_75 I s.x)
    (hvImpl : GaussianRealCondition s.v) :
    ∃ a b, ∀ ϱ, realInProof_75 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using hvImpl
  refine ⟨∑ j, s.β (c j), integratedColumnRank m.F (up realInProof_75 I s), fun ϱ hLamBound_3 => ?_⟩
  have hvalImpl : (up ϱ I s).IsAdmissible PartitionPath.IsNonnegativeFiltration := ⟨h.chain ϱ hLamBound_3, fun j => ⟨c j, hc j⟩⟩
  exact ⟨hf.bGt.sumBound_24 _ c hvalImpl hc, (hf.le _ hvalImpl).trans
    (antitoneOnGtIci m h (fun j => ⟨c j, hc j⟩) le_rfl hLamBound_3 hLamBound_3)⟩

theorem atTopInProof_12 (m : GaussianSeedModel N) :
    FilterTendstoIsAdmissibleValidData atTop (integratedColumnRank m.F) (limUnderEpsilon atTop (integratedColumnRank m.F)) := by
  refine tendstoEpsilonSpec le_rfl m.uniformMordellCountSharpIffRoot.columnFunctionalAxioms fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨realInProof_75, h⟩ := existsEventuallyAtTopEventuallyGeAt (I := I) on
  obtain ⟨a, _, hab⟩ := existsAevalAevalRoots m.uniformMordellCountSharpIffRoot.comapAlgebraMap h hs.2
  let g := fun ϱ => integratedColumnRank m.F (up (max ϱ realInProof_75) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' => antitoneOnGtIci m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ => (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop realInProof_75] with ϱ hLamBound_3
  simp [g, max_eq_left hLamBound_3]

theorem bGtEventuallyGeAtTop (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {𝒰 : Ultrafilter ℝ}
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    FilterTendstoIsAdmissibleValidData 𝒰 f (limUnderEpsilon 𝒰 f) := by
  refine tendstoEpsilonSpec h𝒰 hf.bGt fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨realInProof_75, h⟩ := existsEventuallyAtTopEventuallyGeAt (I := I) on
  obtain ⟨a, b, hab⟩ := existsAevalAevalRoots hf h hs.2
  exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ => f (up ϱ I s))
    (le_principal_iff.2 (((eventually_ge_atTop realInProof_75).filter_mono h𝒰).mono hab))).imp
    fun _ => And.right

namespace FilterTendstoIsAdmissibleValidData
variable {J J' : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} (lim : FilterTendstoIsAdmissibleValidData atTop J J')
  (h : GaussianFunctionalAxioms PartitionPath.IsNonnegativeFiltration J Δ)
include lim h

theorem evalIff {ξ : ℝ} (hξ : 0 < ξ) (hs : s.IsAdmissible IsFinitelySupportedFiltration) : J' (s.evalIff ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := existsElimInrSubring hs
  have hs' : (s.evalIff ξ).IsAdmissible IsFinitelySupportedFiltration := ⟨fun i => aevalIffImpMap.scale (hs.1 i) hξ, hs.2⟩
  have e : ∀ ϱ, up (ξ * ϱ) I (s.evalIff ξ) = (up ϱ I s).evalIff ξ := fun ϱ => by
    simp only [up, FilteredColumnSystem.mapLabels, FilteredColumnSystem.evalIff, liftEqEvalIff hξ]
  refine tendsto_nhds_unique ((lim.tendsto hs' fun i => (on i).evalIff hξ).comp
    (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
  filter_upwards [linearIndependentGtField hs on] with ϱ hvImpl
  simp only [Function.comp_apply, id, e, h.scale _ _ hξ hvImpl]

theorem convexOnGt (hs : s.IsAdmissible IsFinitelySupportedFiltration) : ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := existsElimInrSubring hs
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have t := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
  filter_upwards [linearIndependentGtField hs on] with ϱ hvImpl
  exact (h.convex (up ϱ I s) hvImpl).2 trivial trivial ha hb hab

theorem evalEqZero {x x' : PartitionPath N} (hc : OnCommonChain I x x') (ϑ : ℝ) :
    J' (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (entropyProfileDist I x x') ϑ := by
  have t := lim.tendsto (isAdmissibleInProof_5 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (existsElimInrSubring_2 hc.1 hc.2.1 ϑ)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.1.atTopLift, hc.2.1.atTopLift, eventually_ge_atTop 0]
    with ϱ h1 h2 h0
  have hl := hc.lift h0
  rw [liftIdentity_11, h.pair I _ _ ϑ h1 h2 hl.1, hl.2]
end FilterTendstoIsAdmissibleValidData

theorem atTopGt_3 (m : GaussianSeedModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    GaussianFunctionalAxioms IsFinitelySupportedFiltration (limUnderEpsilon atTop (integratedColumnRank m.F)) fun ℓ => limUnderEpsilon 𝒰 (m.Δ ℓ) :=
  have lim := atTopInProof_12 m
  { columnFunctionalAxioms := lim.bGt le_rfl m.uniformMordellCountSharpIffRoot.columnFunctionalAxioms
    primeDefectAxioms := (⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩ : FilterTendstoIsAdmissibleValidData 𝒰 _ _).letIInProof h𝒰 m.primeDefectAxioms
      fun _ hℓ => bGtEventuallyGeAtTop (m.uniformMordellCountSharpIffRoot.letIBGt hℓ) h𝒰
    unit := fun _ i q hq => lim.limHsEq le_rfl fun t => m.uniformMordellCountSharpIffRoot.unit t i q hq
    scale := fun _ _ => lim.evalIff m.uniformMordellCountSharpIffRoot
    convex := fun _ => lim.convexOnGt m.uniformMordellCountSharpIffRoot
    pair := fun _ _ _ ϑ _ _ hc => lim.evalEqZero m.uniformMordellCountSharpIffRoot hc ϑ }

end ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
