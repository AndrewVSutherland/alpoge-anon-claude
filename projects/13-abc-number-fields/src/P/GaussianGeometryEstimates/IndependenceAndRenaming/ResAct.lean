import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition.filterInProof.MatrixAlgCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.UnivFilterCondition

theorem pushNegEq {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2Filtration.PrimesPminLogPminData φ) (hc : Continuous φ) (x : L2Filtration L) :
    L2Filtration.mapRankPreserving f hvImpl ht (L2Filtration.comp φ h x) = L2Filtration.comp φ h (L2Filtration.mapRankPreserving f hvImpl ht x) := by
  ext a
  rw [L2Filtration.stepIdentity_2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2Filtration.IntegralMapAemeasurableTheory.stepEqTop_4 h _ h1, L2Filtration.IntegralMapAemeasurableTheory.stepEqTop_4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2Filtration.IntegralMapAemeasurableTheory.stepEqBot_4 h _ h2,
        L2Filtration.IntegralMapAemeasurableTheory.stepEqBot_4 h _ h2,
      L2Filtration.botIdentity_2 f hvImpl]
  push_neg at h1 h2
  obtain ⟨b0Impl, hb0Impl⟩ := h1
  obtain ⟨b1Impl, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0Impl, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hb0Impl)⟩
  have hNeInProof : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨b1Impl, hb1⟩
  have hclImpl : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hclImpl.csInf_mem hNeInProof hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2Filtration.IntegralMapAemeasurableTheory.stepIdentity_21 h _ hiff, L2Filtration.IntegralMapAemeasurableTheory.stepIdentity_21 h _ hiff]
  all_goals exact rfl

theorem hBCard : SubmoduleConditionCondition_7 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHeightInProof_8
    obtain ⟨hs, hc⟩ := hM P hP logHeightInProof_8.2
    have hEImpl := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHeightInProof_8.1 _ hEImpl⟩
    rw [hw P hP _ g hEImpl.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem hyHB : SubmoduleConditionCondition_8 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHeightInProof_8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHeightInProof_8
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).actFiltration g (u ⊞₂ u') = u ⊞₂ u'
      rw [GaussianGeometry.subgroupEquivNatAbsEq_2]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP hdimLe).2.1
      have powBoundCastInjective := ArithmeticProofFramework.RadialMetricAction.distBound (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
      have triImpl := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ u')
      linarith

theorem resInProof_12 : SubmoduleConditionCondition_11 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHeightInProof_8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).actFiltration g (ξ • u) = ξ • u
    rw [GaussianGeometry.subgroupEquivNatAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem evalBoundDist : SubmoduleConditionCondition_12 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHeightInProof_8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBoundInProof : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (ArithmeticProofFramework.ArithmeticGaussianGeometry.distBound_3 (A := A) P).dist_le_mul y' y
  have triImpl := dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) u
  linarith

theorem resAct : ArithmeticCondition_92 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHeightInProof_8 E hE
  refine ⟨L2Filtration.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := pushNegEq (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).rank_act g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (L2Filtration.comp φ hφ) (hu g hg))
  · have e1 : A.reduceFiltration P (L2Filtration.comp φ hφ y) = L2Filtration.comp φ hφ (A.reduceFiltration P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop_2 P) hφ hL.continuous y
    rw [e1]
    refine ((L2Filtration.lipschitzWithInProof_4 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end Arithmetic.E.UnivFilterCondition.filterInProof.MatrixAlgCondition
