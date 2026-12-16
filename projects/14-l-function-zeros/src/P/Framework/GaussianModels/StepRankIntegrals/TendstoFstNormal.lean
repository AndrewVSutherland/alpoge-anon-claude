module

public import P.Framework.GaussianModels.StepRankIntegrals.RepresentsColumnFunctional
import P.Framework.GaussianModels.StepRankIntegrals.BoxValuationBoundEq
import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity
import P.Framework.GaussianModels.StepRankIntegrals.ExpIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.YLeValuationBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem RadialMetricAction.wIdentity_8 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := IsCompleteCAT0.distBound_20 ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, RadialMetricAction.distIdentity] at cn
  have hw : w = IsCompleteCAT0.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, midIdentity, ← boxIdentity, smul_smul]
  norm_num
theorem HasGaussianChainLaw.algebraMapMapRingHom {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (hm : M.mass = 1)
    {Q : PartitionPath N → Prop} (hQ : PlusAevalIffScaleMoveAddData Q) {F : PartitionPath N → M.F} (h : HasGaussianChainLaw Q F) :
    F PartitionPath.zero = 0 ∧ (∀ x, Q x → (F x).firstMoment = 0 ∧ radius (F x) = x.norm ∧
      (∀ b, FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.dilate ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' ∧ dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' ∧
      ∀ ϑ, integratedColumnRank F (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  refine ⟨SkelGaussSumVertexParData.valueEqZero_25 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨SkelGaussSumVertexParData.lowIdentity h hx hx' hc, SkelGaussSumVertexParData.distIdentity_11 h hx hx' hc,
      SkelGaussSumVertexParData.valuationBoundIdentity_22 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨SkelGaussSumVertexParData.addEqRange h hx hI, SkelGaussSumVertexParData.addMonoidAlgebraEqSupport h hx hI, SkelGaussSumVertexParData.stepEqNorm h hx hI,
    fun ξ hξ => SkelGaussSumVertexParData.evalIffEqScaleRoots h hQ hx hξ⟩
private theorem liftInProof_23 {I : Finset N} {x : PartitionPath N} (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {ϱ : ℝ}
    (hLamBound_3 : 0 ≤ ϱ) :
    (x.lift ϱ I).IsNonnegativeFiltration := by
  refine ⟨⟨I, h.lift hLamBound_3⟩, fun t ht => ?_⟩
  simp only [PartitionPath.lift, ht, ite_true, PartitionPath.restrict, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact RenamingLeBotIffTheory.valuationBoundEqBot
theorem GaussianSeedModel.liftEqValuationBound (m : GaussianSeedModel N) {I : Finset N} {x : PartitionPath N} (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (PartitionPath.F (coordinatePartition I))) ⊞₂ m.F x := by
  have yz := (h.liftValuationBound le_rfl le_rfl).2.1
  have wyImpl := (h.liftValuationBound ϱ.2 le_rfl).1
  rw [h.valuationEqZero] at yz wyImpl
  exact SkelGaussSumVertexParData.boxValuationBoundEq m.normal (liftInProof_23 hx h ϱ.2) hx (PartitionPath.iteEqLeftEvalIff le_rfl) wyImpl
    (h.liftValuationBound ϱ.2 le_rfl).2.1 yz fun u hu => PartitionPath.valuationBoundIdentity_12 h hu ϱ.2
theorem GaussianSeedModel.rep (m : GaussianSeedModel N) : RepresentsColumnFunctional PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) m.M m.F :=
  ⟨m.mass, (HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal).1, fun _ _ => rfl⟩
private theorem GaussianSeedModel.moveIdentity_31 (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : FilteredColumnSystem N ρ κ) (g : Equiv.Perm (SampleSpace N)) (hs : ∀ i, (s.x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    integratedColumnRank m.F (s.mapLabels (PartitionPath.move g)) = integratedColumnRank m.F s := by
  simp only [diteEqLeftOfFintypeGt, jd, stepCard, FilteredColumnSystem.mapLabels, m.move _ _ _ g hs hg]
private theorem GaussianSeedModel.boxCardIdentityGt (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : FilteredColumnSystem N ρ κ) (I I' : Finset N) (x' : PartitionPath N) (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (on : s.IsSupportedOn I) (hx' : x'.IsNonnegativeFiltration) (hcovInProof : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    integratedColumnRank m.F (s.mapLabels fun x => x.add x') = integratedColumnRank m.F s := by
  have box := SkelGaussSumVertexParData.cardIdentity_46 m.mass hs.2 (m.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _)
    (SubmoduleSystem.submoduleSystemGt _) (fun i a => SubmoduleSystem.GeneratedBy.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => SubmoduleSystem.GeneratedBy.gen ⟨x', a, hx', hcovInProof, rfl⟩) s.β
  simp only [diteEqLeftOfFintypeGt, FilteredColumnSystem.mapLabels,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) hcovInProof hd]
  rw [box, ((HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem GaussianSeedModel.bGt (m : GaussianSeedModel N) : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) := by
  refine ⟨addIdentity_88 m.mass _ m.F, fun x β hx => ?_, cardMatrixLe m.mass _ m.F,
    addIdentityIntegralAddLe m.mass _ m.F, fun s g hs => m.moveIdentity_31 s g hs.1, m.boxCardIdentityGt,
    addEqCard_2 m.mass _ m.F⟩
  simp only [diteEqLeftOfFintypeGt, FilteredColumnSystem.identitySystem, matrixEqSum_3 m.mass, zero_add,
    fun j => ((HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal).2.1 (x j) (hx j)).1]
theorem GaussianSeedModel.uniformMordellCountSharpIffRoot (m : GaussianSeedModel N) : GaussianFunctionalAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) m.Δ := by
  have facts := HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal
  refine ⟨m.bGt, m.primeDefectAxioms, fun s i q hq _ _ => integralCongrAeOfForallEq_2 m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (convexOnUniv m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (diteEqLeftOfFintypeGt m.F (s.withShifts β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).dilate ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [diteEqLeftOfFintypeGt, FilteredColumnSystem.evalIff, e]
  exact mulIdentity_317 m.mass hs.2 ξ _ _
theorem sumBound_28 {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (hJImpl : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      IsRowAllocation v sh w ∧
      d i ≤ logWeightPlusEntropy v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsRowAllocation v sh w ∧ d' ≤ logWeightPlusEntropy v w := by
  refine SkelGaussSumVertexParData.sumBound_52 (l := l ×ˢ 𝓝[>] 0)
    (fun β => (hJImpl β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
theorem matrixLeLam {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsRowAllocation v sh w → logWeightPlusEntropy v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    SkelGaussSumVertexParData.isCompactExpIdentity.bddAbove_image (SkelGaussSumVertexParData.continuousInProof_14 v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, SkelGaussSumVertexParData.subIff_14 h, rfl⟩⟩
theorem logBound_219 {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : IsRowAllocation (fun _ _ => 1) sh w) :
    logWeightPlusEntropy (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have mulLeAdd := h.row ()
  simp [logWeightPlusEntropy] at mulLeAdd ⊢
  rw [eq_sub_of_add_eq' mulLeAdd, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.binEntropy_le_log_two
theorem ColumnFunctionalAxioms.sumBound_24 {Q : PartitionPath N → Prop} {f : ColumnFunctional N} (h : ColumnFunctionalAxioms Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (c : ρ → κ) (hs : s.IsAdmissible Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (FilteredColumnSystem.identitySystem (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [FilteredColumnSystem.identitySystem, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra hNeInProof; exact hq (by simp [hNeInProof])
    exact ⟨rfl, le_rfl⟩
end ArithmeticProofFramework
