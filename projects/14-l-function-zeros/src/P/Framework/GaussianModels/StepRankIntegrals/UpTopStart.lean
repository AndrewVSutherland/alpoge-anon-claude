module
public import P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import P.Framework.GaussianModels.StepRankIntegrals.ChainLiftValidData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace GaussianSeedModel
variable (m : GaussianSeedModel MixedAlphabetIndex)
theorem existsAtTopTendsto : ∃ (J : ColumnFunctional MixedAlphabetIndex) (Δ : ℕ → ColumnFunctional MixedAlphabetIndex), m.IsAdmissibleSubringCondition J ∧ GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ := by
  refine ⟨_, _, ?_, LeOfTendstoOfTendstoCongrTheory.atTopGt_3 m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (LeOfTendstoOfTendstoCongrTheory.atTopInProof_12 m).tendsto hs on

private theorem wIdentity_63 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {w a b : X}
    (hn : radius w ^ 2 = radius (a ⊞₂ b) ^ 2) (hi : conePairing w a + conePairing w b = radius (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  wIdentity ((pow_le_pow_iff_left₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 hn.le) hi.ge

private theorem liftMemIcc_2 {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} {realInProof_75 ϱ : ℝ} (h0 : 0 ≤ realInProof_75)
    (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (hc : ∀ ϱ, realInProof_75 ≤ ϱ → (x.lift ϱ I).IsNonnegativeFiltration ∧ (x'.lift ϱ I).IsNonnegativeFiltration)
    (hLamBound_3 : realInProof_75 ≤ ϱ) (ϑ : ℝ) :
    integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift realInProof_75 I) (x'.lift realInProof_75 I) ϑ) - ϑ) := by
  have hf : LeOfTendstoOfTendstoCongrTheory.ChainLiftValidData realInProof_75 I (FilteredColumnSystem.twoColumnTest x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [FilteredColumnSystem.twoColumnTest],
      fun t ht b => by cases b <;> simp [FilteredColumnSystem.twoColumnTest, hc t ht]⟩
  have hvImpl : GaussianRealCondition (FilteredColumnSystem.twoColumnTest x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [FilteredColumnSystem.twoColumnTest]⟩
  have le := LeOfTendstoOfTendstoCongrTheory.antitoneOnGtIci m hf hvImpl (Set.mem_Ici.2 le_rfl) hLamBound_3 hLamBound_3
  simp only [LeOfTendstoOfTendstoCongrTheory.liftIdentity_11] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.withLpIdentity leTopImpMap m.uniformMordellCountSharpIffRoot (hc ϱ hLamBound_3).1 (hc ϱ hLamBound_3).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem distIdentity_155 {I I' : Finset MixedAlphabetIndex} {x y x' y' : PartitionPath MixedAlphabetIndex} (ofRealIdentity : x.IsNonnegativeFiltration) (subIffAsIdeal : y.IsNonnegativeFiltration)
    (upTop : x'.IsNonnegativeFiltration) (upTop_2 : y'.IsNonnegativeFiltration) (hx : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : PartitionPath MixedAlphabetIndex} {K : Finset MixedAlphabetIndex}, z.IsNonnegativeFiltration → z.IsFiltrationOn K →
      ∀ a, (m.F z).step a ∈ {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F K) Unit S} :=
    fun c o a => SubmoduleSystem.GeneratedBy.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsNonnegativeFiltration → (m.F z).firstMoment = 0 :=
    fun c => (m.rep.addEqRange leTopImpMap m.uniformMordellCountSharpIffRoot c).1
  rw [m.add I I' x x' ofRealIdentity upTop hx hx' hd, m.add I I' y y' subIffAsIdeal upTop_2 hy hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.distIdentity_29 (m.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) m.mass
    (w ofRealIdentity hx) (w upTop hx')
    (w subIffAsIdeal hy) (w upTop_2 hy') ((mean ofRealIdentity).trans (mean subIffAsIdeal).symm)

variable {m} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ)
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)

include hJImpl h r
theorem IsAdmissibleSubringCondition.tendstoGtDist {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨realInProof_75, hEventuallyAtTop⟩ := eventually_atTop.1
    ((hx.atTopLift.and hx'.atTopLift).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, realInProof_75 ≤ ϱ → (x.lift ϱ I).IsNonnegativeFiltration ∧ (x'.lift ϱ I).IsNonnegativeFiltration := fun ϱ hLamBound_3 => (hEventuallyAtTop ϱ hLamBound_3).1
  have h0 : 0 ≤ realInProof_75 := (hEventuallyAtTop realInProof_75 le_rfl).2
  have sq0Impl := fun ϱ (hLamBound_3 : realInProof_75 ≤ ϱ) =>
    m.rep.integrableOnEqIoi leTopImpMap m.uniformMordellCountSharpIffRoot (hc ϱ hLamBound_3).1 (hc ϱ hLamBound_3).2
  have lim : ∀ {y y' : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → y'.IsFiltrationOn I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (FilteredColumnSystem.twoColumnTest y y' ϑ))) :=
    fun hy hy' ϑ => (hJImpl (FilteredColumnSystem.twoColumnTest _ _ ϑ) I (LeOfTendstoOfTendstoCongrTheory.isAdmissibleInProof_5 ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (LeOfTendstoOfTendstoCongrTheory.existsElimInrSubring_2 hy hy' ϑ)).congr fun ϱ => by rw [← LeOfTendstoOfTendstoCongrTheory.liftIdentity_11]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (integratedColumnRank m.F (FilteredColumnSystem.twoColumnTest (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (sq0Impl realInProof_75 le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop realInProof_75] with ϱ hLamBound_3 using (sq0Impl ϱ hLamBound_3).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop realInProof_75] with ϱ hLamBound_3
        refine Eventually.of_forall fun ϑ => ?_
        have a := liftMemIcc_2 m h0 hx hx' hc hLamBound_3 ϑ
        have b := liftMemIcc_2 m h0 hx' hx (fun t ht => (hc t ht).symm) hLamBound_3 ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.integrableOnEqIoi aevalIffImpMap h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop realInProof_75] with ϱ hLamBound_3 using (sq0Impl ϱ hLamBound_3).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem IsAdmissibleSubringCondition.distIdentity_24 (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (hJImpl.tendstoGtDist h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (hJImpl.tendstoGtDist h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.liftIdentity_10, hx'.liftIdentity_10]

omit hJImpl in
private theorem matrixIdentity_748 {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (hc : PartitionPath.OnCommonChain I x x') :
    conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' := by
  have n : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → radius (F z) ^ 2 = PartitionPath.entropyProfilePairing I z z := fun hz => by
    rw [(r.addEqRange aevalIffImpMap h ⟨I, hz⟩).2, hz.normEqValuationBound]
  have e := integrableOnEqIoi (F x) (F x')
  rw [n hc.1, n hc.2.1, r.distEqValuationBound aevalIffImpMap h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1] at e
  linarith

private theorem IsAdmissibleSubringCondition.distIdentity_86 {I I' : Finset MixedAlphabetIndex} {x y x' y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I)
    (hy : y.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((hJImpl.tendstoGtDist h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hJImpl.tendstoGtDist h r hx hy).pow 2).add ((hJImpl.tendstoGtDist h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.atTopLift, hy.atTopLift,
    hx'.atTopLift, hy'.atTopLift] with ϱ h0 c c' d d'
  rw [PartitionPath.liftIdentity_9 hx hx' hd h0, PartitionPath.liftIdentity_9 hy hy' hd h0]
  exact distIdentity_155 m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem IsAdmissibleSubringCondition.add (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (PartitionPath.zero : PartitionPath MixedAlphabetIndex).IsFiltrationOn I := PartitionPath.aevalIff_6
  have z' : (PartitionPath.zero : PartitionPath MixedAlphabetIndex).IsFiltrationOn I' := PartitionPath.aevalIff_6
  have sq := fun {y y' : PartitionPath MixedAlphabetIndex} (hy : y.IsFiltrationOn I) (hy' : y'.IsFiltrationOn I') =>
    hJImpl.distIdentity_86 h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := hJImpl.distIdentity_86 h r hx z z' hx' hd
  have inlEqPow : PartitionPath.zero.add x' = x' := by rw [PartitionPath.add_comm', PartitionPath.aevalIffEqX]
  simp only [PartitionPath.aevalIffEqX, inlEqPow, r.zero, dist_self, ← radius.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := integrableOnEqIoi (F (x.add x')) (F x)
  have e2 := integrableOnEqIoi (F (x.add x')) (F x')
  have e3Impl := integrableOnEqIoi (F x) (F x')
  refine wIdentity_63 ?_ ?_ <;> rw [powEqMatrix] <;> linarith

theorem IsAdmissibleSubringCondition.lift (ϱ : ℝ≥0) (I : Finset MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFiltrationOn I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).IsFiltrationOn I := hx.lift ϱ.coe_nonneg
  have algebraMapInProof := hx.liftValuationBound ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.liftValuationBound ϱ.coe_nonneg le_rfl
  have c1 := hx.liftValuationBound le_rfl le_rfl
  rw [hx.valuationEqZero] at c0 c1
  have hT : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I := algebraMapInProof.2.1.2.1
  have n : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → radius (F z) ^ 2 = PartitionPath.entropyProfilePairing I z z := fun hz => by
    rw [(r.addEqRange aevalIffImpMap h ⟨I, hz⟩).2, hz.normEqValuationBound]
  have n1 := n hL
  have n2Impl := n hT
  have toNNRealSubmodule := n hx
  have i2Impl := matrixIdentity_748 h r algebraMapInProof.2.1
  have i3Impl := matrixIdentity_748 h r c0.1
  have powBoundInProof_12 := matrixIdentity_748 h r c1.2.1.symm
  have l1 := PartitionPath.valuationBoundIdentity_12 hx hL ϱ.coe_nonneg
  have l2Impl := PartitionPath.valuationBoundIdentity_12 hx hT ϱ.coe_nonneg
  have expLeNorm := PartitionPath.valuationBoundIdentity_12 hx hx ϱ.coe_nonneg
  have k1Impl := PartitionPath.valuationBoundIdentity_4 I (PartitionPath.F (coordinatePartition I)) (x.lift ϱ I)
  have k2Impl := PartitionPath.valuationBoundIdentity_4 I x (x.lift ϱ I)
  have k3 := PartitionPath.valuationBoundIdentity_4 I x (PartitionPath.F (coordinatePartition I))
  refine wIdentity_63 ?_ ?_ <;>
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_4] <;> try rw [matrixIdentity_2]
  · linear_combination n1 + l1 + (ϱ : ℝ) * k1Impl + k2Impl + (ϱ : ℝ) * l2Impl + expLeNorm + (ϱ : ℝ) * k3
      - (ϱ : ℝ) ^ 2 * n2Impl - toNNRealSubmodule - 2 * (ϱ : ℝ) * powBoundInProof_12
  · linear_combination (ϱ : ℝ) * i2Impl + i3Impl + (ϱ : ℝ) * l2Impl + expLeNorm + (ϱ : ℝ) * k3
      - (ϱ : ℝ) ^ 2 * n2Impl - toNNRealSubmodule - 2 * (ϱ : ℝ) * powBoundInProof_12
end GaussianSeedModel

end ArithmeticProofFramework
