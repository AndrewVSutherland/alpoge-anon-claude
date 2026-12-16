module
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ExistsNatOneDivLtTendstoOneDivAddTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem hSSIdentityMem {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) : v.T.o ∈ v.T.C Unit := by
  simpa [ClosedSubmoduleSystem.nIdentity] using ClosedSubmoduleSystem.hSSIdentityMem (T := v.T) (ι := Unit)

theorem submoduleSystemSubMem_2 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) : v.T.o ∈ v.T.L Unit := by
  simpa [ClosedSubmoduleSystem.nIdentity] using v.T.pow_mem Unit

theorem quantitativeInProof_20 {𝔏 : Type} [CompleteRankLattice 𝔏] {z : L2Filtration 𝔏} {φ : ℝ} (hz : StepCondition z φ) : z.LowStepFtopData φ :=
  ⟨fun _ ha => hz.stepEqTop_2 ha, hz.2⟩

theorem closedBotLeLe {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z : L2Filtration 𝔏} {φ : ℝ} (hz : StepCondition z φ) :
    (v.realizeFiltration z).pt.1 ≤ v.T.scale (-φ) v.T.o := by
  refine v.grpOverBound_3 (quantitativeInProof_20 hz) (v.T.hSTendstoMem _ (submoduleSystemSubMem_2 v)) fun β => ?_
  by_cases hβ : φ < β
  · rw [hz.2 β hβ, v.subEqBot, ClosedSubmoduleSystem.subEqBot_4]
    exact bot_le
  · have hp := v.pure (z.step β)
    have ho : v.realize (z.step β) ≤ v.T.o := by simpa [ClosedSubmoduleSystem.nIdentity] using hp.2.1
    calc v.T.scale (-β) (v.realize (z.step β)) ≤ v.T.scale (-β) v.T.o :=
          (ClosedSubmoduleSystem.monotoneInProof (-β) hp.1 (hSSIdentityMem v)).2 ho
      _ ≤ v.T.scale (-φ) v.T.o := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) (hSSIdentityMem v)

theorem addLeInlBound {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z : L2Filtration 𝔏} {φ δ : ℝ} (hz : StepCondition z φ)
    (hδ : 0 < δ) : v.T.scale (φ + δ) v.T.o ≤ (v.realizeFiltration (z.discretize δ 0 hδ)).pt.1 := by
  have hRangeStepIdentity := v.isLUB_realizeFiltration _ (hz.rangeInlBound_2 hδ)
  have htop : (z.discretize δ 0 hδ).step (-(φ + δ)) = ⊤ := (hz.inlBound hδ).stepEqTop_2 le_rfl
  have := hRangeStepIdentity.1 ⟨-(φ + δ), rfl⟩
  simpa only [htop, v.subIdentity_2, neg_neg] using this

theorem addGe {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => ?_⟩
  have : (K : ℝ) ≤ k := by exact_mod_cast hk
  calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hK.le

theorem addBound_500 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z : L2Filtration 𝔏} {φ ε : ℝ} (hz : StepCondition z φ)
    (hε : 0 < ε) : v.T.scale (φ + ε) v.T.o ≤ (v.realizeFiltration z).pt.1 := by
  set c : v.T.toLatticeSystem.L Unit := ⟨v.T.scale (φ + ε) v.T.o, v.T.hSTendstoMem _ (submoduleSystemSubMem_2 v)⟩
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  let w : ℕ → L2Filtration 𝔏 := fun k => z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)
  have hlim : Tendsto (fun k : ℕ => RealValuedLattice.rankDistance (v.realizeFiltration (w k)).pt (v.realizeFiltration z).pt) atTop (𝓝 0) := by
    have hTendstoIdentity_17 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hupImpl : Tendsto (fun k : ℕ => √(ShiftLattice.rank (v.T.toLatticeSystem.L Unit)) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by simpa using hTendstoIdentity_17.const_mul (√(ShiftLattice.rank (v.T.toLatticeSystem.L Unit)))
    refine squeeze_zero (fun k => RealValuedLattice.valueNonneg_8 _ _) (fun k => ?_) hupImpl
    refine (L2Point.rankBound _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc dist (v.realizeFiltration (w k)) (v.realizeFiltration z) ≤ dist (w k) z := by
          simpa using v.lipschitzWithInProof_5.dist_le_mul (w k) z
      _ = dist z (w k) := dist_comm _ _
      _ ≤ 1 / ((k : ℝ) + 1) * √(totalRank 𝔏) := L2Filtration.distLeMul (hδ k) z
      _ = 1 / ((k : ℝ) + 1) := by rw [v.totalRank_eq_one, Real.sqrt_one, mul_one]
  have logHeightLeFinrank : ∀ᶠ k : ℕ in atTop, c ≤ (v.realizeFiltration (w k)).pt := by
    obtain ⟨K, hK⟩ := addGe hε
    filter_upwards [eventually_ge_atTop K] with k hk
    show v.T.scale (φ + ε) v.T.o ≤ (v.realizeFiltration (w k)).pt.1
    exact (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith [hK k hk]) (hSSIdentityMem v)).trans (addLeInlBound v hz (hδ k))
  exact RealValuedLattice.xLeY_2 (a := fun _ => c) (x := c)
    (by simpa [RealValuedLattice.valueEqZero_30] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    hlim logHeightLeFinrank

theorem closedMonotoneLe_2 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z : L2Filtration 𝔏} {φ : ℝ} (hz : StepCondition z φ) :
    v.T.scale φ v.T.o ≤ (v.realizeFiltration z).pt.1 := by
  have hN := (v.realizeFiltration z).pt.2
  refine ClosedSubmoduleSystem.aLeN hN fun ε hε => ?_
  have hC : v.T.scale (φ + ε) v.T.o ∈ v.T.C Unit := v.T.scale_mem_C _ _ (hSSIdentityMem v)
  have h := (ClosedSubmoduleSystem.monotoneInProof (-ε) hC (v.T.L_le_C Unit hN)).2 (addBound_500 v hz hε)
  rwa [← ClosedSubmoduleSystem.singleEqMul _ _ (hSSIdentityMem v), show -ε + (φ + ε) = φ by ring] at h

theorem boundedDegree_46 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {y : L2Filtration 𝔏} {φ : ℝ} (hφ : 0 ≤ φ)
    (hy : StepCondition y.shiftByNegFirstMoment φ) : v.T.BoundedDegreeImpl (v.isUnitIffEval y).pt.1 φ :=
  ⟨closedMonotoneLe_2 v hy, closedBotLeLe v hy⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ExistsNatOneDivLtTendstoOneDivAddTheory
