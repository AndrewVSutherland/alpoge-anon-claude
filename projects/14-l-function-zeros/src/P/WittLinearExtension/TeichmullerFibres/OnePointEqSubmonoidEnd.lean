module
public import P.WittLinearExtension.TeichmullerFibres.SubfieldDistinct
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.SubfieldEqMatrix
public import P.WittLinearExtension.TeichmullerFibres.KeyStep
public import P.WittLinearExtension.TeichmullerFibres.HyPos
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StarPosSpec
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

private theorem distIdentity_101 {L : Type} [CompleteRankLattice L] (e : subgroupInProof_17 L) (a b : L2Filtration L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : L2Filtration L, dist u v ^ 2 = conePairing u u + conePairing v v - 2 * conePairing u v := by
    intro u v
    simp only [conePairing, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, subgroupInProof_17.matrixIdentity_9, subgroupInProof_17.matrixIdentity_9, subgroupInProof_17.matrixIdentity_9]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem onePointEqSubmonoidEnd (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) (hNu : N.up.firstMoment = 0) (hNdImpl : N.totalDegreeIffEval.firstMoment = 0)
    {y : M.F} (hy : y.firstMoment = 0) (hfp : AtTopOfForallCondition N p fun _ (_ : Unit) => y) (x : PrimeFieldClosure p → M.F)
    (hx : ∀ s : (PrimeFieldClosure p)ˣ, ArtinLSeries.WittLinearExtension.AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • y) (x s)) :
    ∃ ξ : MonotoneCharZeroCondition p M, ξ.MatrixSubmonoidEndCondition ∧
      (∀ s : PrimeFieldClosure p, s ≠ 0 → s ≠ 1 → ξ.ringHomBound (s : OnePoint (PrimeFieldClosure p)) = x s) ∧
      submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up ξ = -conePairing N.totalDegreeIffEval y ∧
      submonoidEnd.isIntegralToSubring OnePoint.infty N.totalDegreeIffEval ξ = -conePairing N.up y ∧
      ξ.ringHomEqSupport ≤ -conePairing N.up y - conePairing N.totalDegreeIffEval y := by
  classical
  haveI : CompleteSpace (MonotoneCharZeroCondition p M) := L2Filtration.completeSpace
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, hFactorialIdentity⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have hStepEqTop : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.truncate n).step a = ⊤ := by
    intro n a ha
    rw [L2Filtration.stepIdentity, if_pos ha.le]
  have hStepEqBot : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.truncate n).step a = ⊥ := by
    intro n a ha
    rw [L2Filtration.stepIdentity, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have hfpA : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.TorCondition p D (max c 0) (y.truncate n) :=
    fun n D hD => TorStepTheory.maxInProof_74 (hFactorialIdentity D hD ()) _
  choose ξ hfin torsionPoints_37 hContradiction_2 torsionPoints_38 torsionPoints using fun n : ℕ =>
    TorStepTheory.subfieldEqMatrix_2 aevalIdentityEqZero_2 hNu hNdImpl (hStepEqTop n) (hStepEqBot n) (hfpA n)
  have hSLeUniv : ∀ (n : ℕ) (s : (PrimeFieldClosure p)ˣ), (s : PrimeFieldClosure p) ≠ 1 →
      (ξ n).ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (x s).truncate n := by
    intro n s hs
    obtain ⟨K, hK⟩ := torsionPoints_37 n
    obtain ⟨c', hc'⟩ := hx s
    refine ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.xEqY_2 p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [TorStepTheory.subgroupSubIdentity_2] at h1
    have h2 := TorStepTheory.keyStep (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have hDistEqBy_35 : ∀ (n : ℕ) (s : (PrimeFieldClosure p)ˣ), dist ((x s).truncate n) (x s) ≤ dist y (y.truncate n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.truncate n) +
        2 * (|c'| / (p : ℝ) ^ D * √(ArithmeticProofFramework.totalRank (M.Sub Unit)))) atTop (𝓝 (dist y (y.truncate n))) := by
      have := (((ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.tendstoPeriodic p |c'|).mul_const
        (√(ArithmeticProofFramework.totalRank (M.Sub Unit)))).const_mul 2).const_add (dist y (y.truncate n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(ArithmeticProofFramework.totalRank (M.Sub Unit)) :=
      ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.distBound_35 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).truncate n) ((g • y).truncate n) ≤ dist (x s) (g • y) := by
      simpa using (L2Filtration.lipschitzWithGtLam (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).truncate n = g • (y.truncate n) := (TorStepTheory.subgroupSubIdentity_2 _ _ _).symm
    have e3Impl : dist ((g • y).truncate n) (g • y) = dist y (y.truncate n) := by
      rw [e2, distIdentity_101, dist_comm]
    have t := dist_triangle4 ((x s).truncate n) ((g • y).truncate n) (g • y) (x s)
    have e4 := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.truncate n) with he
  have he0 : Tendsto e atTop (𝓝 0) := L2Filtration.tendstoGtDist_2 y
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun a : PrimeFieldClosure p => (a : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  have hValuedStrictBound : ∀ᶠ s : OnePoint (PrimeFieldClosure p) in cofinite,
      ∃ u : (PrimeFieldClosure p)ˣ, (u : PrimeFieldClosure p) ≠ 1 ∧ s = ((u : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    have hfin : ({((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty} :
        Set (OnePoint (PrimeFieldClosure p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra hNeInProof
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hNeInProof
      obtain ⟨h0, h1, -⟩ := hNeInProof
      have h0Impl : a ≠ 0 := fun h => h0 (by rw [h])
      have h1Impl : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a h0Impl, h1Impl, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, radius a ^ 2 + radius b ^ 2 - 2 * conePairing a b = dist a b ^ 2 := by
      intro a b
      simp only [conePairing]
      ring
    have lim : Tendsto (fun s => radius (ξ n) ^ 2 + radius (ξ m) ^ 2 - 2 * conePairing ((ξ n).ringHomBound s) ((ξ m).ringHomBound s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((submonoidEnd.tendstoGtMatrix (ξ n) (ξ m)).const_mul 2).const_sub (radius (ξ n) ^ 2 + radius (ξ m) ^ 2)
      convert this using 2
      simp only [conePairing]
      ring
    have hb : ∀ᶠ s in cofinite,
        radius (ξ n) ^ 2 + radius (ξ m) ^ 2 - 2 * conePairing ((ξ n).ringHomBound s) ((ξ m).ringHomBound s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [hValuedStrictBound] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← submonoidEnd.matrixIdentityMatrixEq (ξ n) ((u : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
        ← submonoidEnd.matrixIdentityMatrixEq (ξ m) ((u : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), hSLeUniv n u hu, hSLeUniv m u hu, key]
      have t := dist_triangle ((x u).truncate n) (x u) ((x u).truncate m)
      have h1 := hDistEqBy_35 n u
      have h2 := hDistEqBy_35 m u
      have h3 := dist_comm (x (u : PrimeFieldClosure p)) ((x u).truncate m)
      have h4 : dist ((x u).truncate n) ((x u).truncate m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have residueEqZero_2 : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have hCauchySeqEqBy : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨inlInr_2, inlInr⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨inlInr_2, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [inlInr m hm, inlInr n hn]
  obtain ⟨hTransApply, hlim⟩ := cauchySeq_tendsto_of_complete hCauchySeqEqBy
  have hTendstoIdentity_16 : Tendsto (fun n : ℕ => y.truncate n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using L2Filtration.tendstoGtDist_2 y)
  have hOnePointIdentity_7 : ∀ s : PrimeFieldClosure p, s ≠ 0 → s ≠ 1 → hTransApply.ringHomBound (s : OnePoint (PrimeFieldClosure p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).ringHomBound (s : OnePoint (PrimeFieldClosure p))) atTop (𝓝 (hTransApply.ringHomBound s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => submonoidEnd.distBound_21 (ξ n) hTransApply _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).ringHomBound (s : OnePoint (PrimeFieldClosure p))) atTop (𝓝 (x s)) := by
      have e5 : ∀ n, (ξ n).ringHomBound (s : OnePoint (PrimeFieldClosure p)) = (x s).truncate n :=
        fun n => hSLeUniv n (Units.mk0 s h0) h1
      simp_rw [e5]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using L2Filtration.tendstoGtDist_2 (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up hTransApply = -conePairing N.totalDegreeIffEval y := by
    have h1 := LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtMatrix_2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up (ξ n)) atTop
        (𝓝 (-conePairing N.totalDegreeIffEval y)) := by
      simp_rw [hContradiction_2]
      exact (LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLim tendsto_const_nhds hTendstoIdentity_16).neg
    exact tendsto_nhds_unique h1 h2
  have hCIdentity_3 : submonoidEnd.isIntegralToSubring OnePoint.infty N.totalDegreeIffEval hTransApply = -conePairing N.up y := by
    have h1 := LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtMatrix_2 OnePoint.infty (tendsto_const_nhds (x := N.totalDegreeIffEval)) hlim
    have h2 : Tendsto (fun n => submonoidEnd.isIntegralToSubring OnePoint.infty N.totalDegreeIffEval (ξ n)) atTop (𝓝 (-conePairing N.up y)) := by
      simp_rw [torsionPoints_38]
      exact (LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLim tendsto_const_nhds hTendstoIdentity_16).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -conePairing N.up (y.truncate n) - conePairing N.totalDegreeIffEval (y.truncate n)) atTop
      (𝓝 (-conePairing N.up y - conePairing N.totalDegreeIffEval y)) :=
    (LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLim tendsto_const_nhds hTendstoIdentity_16).neg.sub
      (LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLim tendsto_const_nhds hTendstoIdentity_16)
  have hB : 0 ≤ -conePairing N.up y - conePairing N.totalDegreeIffEval y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (torsionPoints n)
  have hDn : ∀ n, (ξ n).matrixInProof_16 ≤ ENNReal.ofReal (-conePairing N.up (y.truncate n) - conePairing N.totalDegreeIffEval (y.truncate n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (torsionPoints n)
  have hle : hTransApply.matrixInProof_16 ≤ ENNReal.ofReal (-conePairing N.up y - conePairing N.totalDegreeIffEval y) := by
    refine (submonoidEnd.matrixLeLiminf hTransApply ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hDn)
  have hNeTopOfLeNeTopIdentity : hTransApply.MatrixSubmonoidEndCondition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hMatrixEqBy_54 : hTransApply.ringHomEqSupport ≤ -conePairing N.up y - conePairing N.totalDegreeIffEval y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨hTransApply, hNeTopOfLeNeTopIdentity, hOnePointIdentity_7, hc0, hCIdentity_3, hMatrixEqBy_54⟩

end ArtinLSeries.ProjectiveLineCones
