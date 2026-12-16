import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.UnivFilterCondition

theorem negAddRevEq_3 {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

theorem dependsOnInProof_10 {Γ : Type} {E : MixedSampleSpace → Γ} {J J' : Finset MixedAlphabetIndex} (h : DependsOn E (J : Set MixedAlphabetIndex))
    (hJImpl : J ⊆ J') :
    DependsOn E (J' : Set MixedAlphabetIndex) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJImpl (Finset.mem_coe.1 hi)))

theorem valuationIdentity_6 {ι : Type} (W : Finset ι) (q : ι → Finset MixedAlphabetIndex → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MixedAlphabetIndex, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJImpl⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJImpl
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem xLeSqrt_3 {X r D δ : ℝ} (hClosedBallMembership : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hAddNeZero : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hAddNeZero 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hClosedBallMembership hB two_ne_zero).1 hsq

theorem powEqDist {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    radius (y ⊞₂ g • y).shiftByNegFirstMoment ^ 2 = 4 * radius y.shiftByNegFirstMoment ^ 2 - dist y (g • y) ^ 2 := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hnm : radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := CastRingHomSeparableCondition.isometryDistEqEq_3 g y
  have spanUniv_33 : (g • y).firstMoment = y.firstMoment := GaussianGeometry.subgroupEquivMatrixEq A.toGaussianGeometry g y
  have e1 := RadialMetricAction.powEqMatrix y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have e2 := RadialMetricAction.integrableOnEqIoi y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment
  have e3Impl : dist y (g • y) ^ 2 = dist y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment ^ 2 := by
    rw [L2Filtration.distIdentity_12 hm y (g • y), spanUniv_33]; ring
  rw [← negAddRevEq_3]
  rw [hnm] at e1 e2
  linarith

theorem heightTransferHlocMon (hR : HeightTransferSubmoduleCondition) (hX : SubmoduleSubgroupEquivCondition_4) (hD : MetricSpaceMulActionCondition) (hF : SubgroupEquivDisjointCondition) : SubgroupEquivCardCondition := by
  classical
  have hT : HeightTransferImpl := hR.2.2.2.1
  have hlocMon : SubgroupEquivSupportMonomial := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m finrankLog_3 withTopInProof_4 he hAddLeFoldl
  obtain ⟨onePointData, cInProof_3, hDy⟩ := id finrankLog_3
  have transferInProof_4 : ∀ g : subgroupEquiv, S.SubmoduleCondition (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hlocMon d y S.ratFuncSubmodule g onePointData cInProof_3
    exact (show A.IsFiniteStepGenerated (g • y) ∧ BinaryForms.IsIntegerStepWithin (g • y) S.ratFuncSubmodule ∧ d.D (g • y) ≤
        S.TrdegOverCondition from ⟨a, b, c.le.trans hDy⟩)
  have htrImpl : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  have algebraMapInProof_147 : ∀ (P : Nat.Primes) (k : subgroupEquiv), A.reduceFiltration P (k • y) = k • A.reduceFiltration P y :=
      fun P k => A.resIdentity_5 P k y
  obtain ⟨B1Impl, hB1, h1⟩ := withTopInProof_4
  obtain ⟨N₀, hN₀⟩ := valuationIdentity_6 S.W (fun P J => P ∉ B1Impl → ∃ (Γ : Type) (E : MixedSampleSpace → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set MixedAlphabetIndex) ∧ Indep E (ResidueGeometry.submoduleSize I) ∧ (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧
      dist (A.reduceFiltration P y) w ≤ e)
    (fun P J J' hJImpl hq hP => by
      obtain ⟨Γ, E, w, hE, hrestImpl⟩ := hq hP
      exact ⟨Γ, E, w, dependsOnInProof_10 hE hJImpl, hrestImpl⟩)
    (fun P hP => by
      by_cases logHeightInProof_8 : P ∈ B1Impl
      · exact ⟨∅, fun h => absurd logHeightInProof_8 h⟩
      · obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := h1 P hP logHeightInProof_8
        obtain ⟨J, hJImpl⟩ := overIndep_2.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJImpl, overIndep_2, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1Impl → ∃ (Γ : Type) (E : MixedSampleSpace → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) ∧ Indep E (ResidueGeometry.submoduleSize I) ∧
      (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e := fun P hP logHeightInProof_8 => by
    obtain ⟨Γ, E, w, hE, hrestImpl⟩ := hN₀ P hP logHeightInProof_8
    exact ⟨Γ, E, w, dependsOnInProof_10 hE Finset.subset_union_right, hrestImpl⟩
  obtain ⟨g, K', hK', hEx⟩ := ResidueGeometry.existsDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1Impl : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1Impl : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have onePointInfty_2 : DisjointRenamingCondition I g := by
    unfold DisjointRenamingCondition; exact ⟨(I ∪ N₀) \ I ∪ K', hd1Impl, (ResidueGeometry.EquivPermCondition.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfarImpl, homogeneousComponentMemMove⟩ := hF y onePointData (I ∪ N₀)
  obtain ⟨MatrixDetCondition, frameInProof_3, h3⟩ := hT S y (g' • y) finrankLog_3 (transferInProof_4 g')
  obtain ⟨P, hPW, logHeightInProof_8⟩ : ∃ P ∈ S.W, P ∉ B1Impl ∪ MatrixDetCondition := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1Impl ∪ MatrixDetCondition from fun P hP => hno P hP)
    have hc2Impl := Finset.card_union_le B1Impl MatrixDetCondition
    have hc : (S.W.card : ℝ) ≤ B1Impl.card + MatrixDetCondition.card := by exact_mod_cast hc1.trans hc2Impl
    have h0 : (0 : ℝ) ≤ MatrixDetCondition.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN P hPW logHeightInProof_8.1
  obtain ⟨-, -, lamInProof_82, -⟩ := h3 P hPW logHeightInProof_8.2
  rw [algebraMapInProof_147 P g'] at lamInProof_82
  have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Impl hd2Impl (dependsOnInProof_10 primesInProof_23 hsub1Impl) hEx overIndep_2
  have hIndepEqHNN : Indep (moveVar g' E) E := ResidueGeometry.indepInProof (homogeneousComponentMemMove E primesInProof_23) primesInProof_23 hNN'.symm
  have heq := hD E w g g' hfix hGDivisibility.1 hIndepEqHNN
  have hlip : dist (A.reduceFiltration P y) (A.reduceFiltration P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.distBound_3 P).dist_le_mul y (g • y)
  rw [algebraMapInProof_147 P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFiltration P y) (g • A.reduceFiltration P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFiltration P y) w (g' • w) (g' • A.reduceFiltration P y)
  have b1Impl := _root_.dist_smul g (A.reduceFiltration P y) w
  have b2Impl := _root_.dist_smul g' w (A.reduceFiltration P y)
  have b3Impl := dist_comm w (A.reduceFiltration P y)
  have hd' : Real.sqrt 2 * radius y.shiftByNegFirstMoment ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment := mul_nonneg (Real.sqrt_nonneg _) (RadialMetricAction.valueNonneg _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfarImpl, mul_pow, hs]
  have hchain : Real.sqrt 2 * radius y.shiftByNegFirstMoment - (4 * e + S.algebraicIndependentEqZero) ≤ dist y (g • y) := by linarith
  have hnorm : radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment + (4 * e + S.algebraicIndependentEqZero) :=
    xLeSqrt_3 (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) (by linarith) dist_nonneg
        (powEqDist g y) hchain
  obtain ⟨B2Impl, hB2, h2⟩ := hT S y (g • y) finrankLog_3 (transferInProof_4 g)
  refine ⟨g, onePointInfty_2, hnorm, ?_⟩
  unfold SubmoduleFinrankBoundCondition_2 PrimesPminLogPminData.EvalGtNcardCondition
  refine ⟨B1Impl ∪ B2Impl, ?_, fun Q hQ hQLeB => ?_⟩
  · have hc := Finset.card_union_le B1Impl B2Impl
    have hc' : ((B1Impl ∪ B2Impl).card : ℝ) ≤ B1Impl.card + B2Impl.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQLeB
    obtain ⟨Γ, E, w, primesInProof_23, overIndep_2, hfix, hdist⟩ := hN Q hQ hQLeB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQLeB.2
    rw [algebraMapInProof_147 Q g] at h2b
    have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Impl hd2Impl (dependsOnInProof_10 primesInProof_23 hsub1Impl) hEx overIndep_2
    refine ⟨Γ × Γ, ResidueGeometry.pairVariables (moveVar g E) E, w ⊞₂ g • w, hGDivisibility.2, fun h hh => ?_, ?_⟩
    · have hA : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F : MixedSampleSpace → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h E = E := congrArg (fun F : MixedSampleSpace → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show moveVar g⁻¹ (moveVar h (moveVar g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := GaussianGeometry.subgroupEquivNatAbsEq_2 (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RadialMetricAction.distBound (A.reduceFiltration Q y) (g • A.reduceFiltration Q y) w (g • w)
      have b1Impl := _root_.dist_smul g (A.reduceFiltration Q y) w
      have triImpl := dist_triangle (A.reduceFiltration Q (y ⊞₂ g • y)) (A.reduceFiltration Q y ⊞₂ g • A.reduceFiltration Q y) (w ⊞₂ g • w)
      linarith

theorem arithmeticFilter_3 : ArithmeticCondition_108 := fun _ _ hR hX hD hF => heightTransferHlocMon hR hX hD hF

end Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition
