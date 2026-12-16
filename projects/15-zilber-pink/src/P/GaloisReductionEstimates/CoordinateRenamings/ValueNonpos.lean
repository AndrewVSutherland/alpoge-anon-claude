module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.CoordinateRenamings.ValueNonpos2
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L}

theorem valueNonpos_6 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {I₀ MatrixSuccCondition : Finset MixedAlphabetIndex} (hd : Disjoint I₀ MatrixSuccCondition)
    {a : PartitionPath MixedAlphabetIndex} (ha : a.IsFinitelySupportedFiltration) (hu : RenamingDisjointCondition I₀ (h.W.F a)) {x : h.W.M.F} (hx : RenamingDisjointCondition MatrixSuccCondition x)
    (hx0 : x.firstMoment = 0) : (h.surjectiveIffValuation p).b (h.W.F a) ((h.surjectiveIffValuation p).isUnitIffEval x) ≤ 0 := by
  obtain ⟨I, haI⟩ := ha
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := ZeroFreeHalfPlane.existsDisjointRenaming_3 haI (I \ I₀) (I ∪ I₀ ∪ MatrixSuccCondition) (fun n hn => by simp [hn])
  have hDisjointEqDisjointOfSubsetRight : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hDisjointEqDisjointOfSubsetRight_2 : Disjoint T' MatrixSuccCondition := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : h.W.F (a.move g₀.1) = h.W.F a := by
    have h1 : g₀ • h.W.F a = h.W.F a :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hDisjointEqDisjointOfSubsetRight.symm⟩)
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ ⟨I, haI⟩] at h1
    exact h1
  set p₂ := a.move g₀.1 with moveInProof_10
  set I₂ := (I \ (I \ I₀)) ∪ T' with disjointOfSubsetRight
  have hI₂ : Disjoint I₂ MatrixSuccCondition := by
    refine Finset.disjoint_union_left.mpr ⟨?_, hDisjointEqDisjointOfSubsetRight_2⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have hDisjointOfSubsetRight : p₂.IsFinitelySupportedFiltration := ⟨I₂, hp₂⟩
  have hvol : (h.surjectiveIffValuation p).integralIdentity ((h.surjectiveIffValuation p).isUnitIffEval x) = 0 := ((h.surjectiveIffValuation p).integralIdentityIdentity x x).2.1
  set β := (h.surjectiveIffValuation p).b (h.W.F a) ((h.surjectiveIffValuation p).isUnitIffEval x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : PartitionPath MixedAlphabetIndex) (K : Finset MixedAlphabetIndex), q.IsFiltrationOn K ∧ Disjoint K MatrixSuccCondition ∧
      radius (h.W.F q) ^ 2 = N * radius (h.W.F a) ^ 2 ∧ (N : ℝ) * β ≤ (h.surjectiveIffValuation p).b (h.W.F q) ((h.surjectiveIffValuation p).isUnitIffEval x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, hIrreducibleIdentity, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := ZeroFreeHalfPlane.existsDisjointRenaming_3 hp₂ I₂ (I₂ ∪ K ∪ MatrixSuccCondition) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).IsFiltrationOn J' := hp₃.elimConditionMonoFinite (by intro n hn; simp at hn ⊢; tauto)
      have hDisjointEqDisjointOfSubsetRight_3 : Disjoint J' MatrixSuccCondition := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have hDisjointIdentity_2 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, hDisjointEqDisjointOfSubsetRight_3.symm⟩)
      have hu' : h.W.F (p₂.move g.1) = g • h.W.F a := by
        rw [← hF, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ hDisjointOfSubsetRight]
      have hqPImpl : q.IsFinitelySupportedFiltration := ⟨K, hIrreducibleIdentity⟩
      have hMoveIdentity_3 : (p₂.move g.1).IsFinitelySupportedFiltration := ⟨J', hp₃'⟩
      have hq0Impl : (h.W.F q).firstMoment = 0 := (h.W.normIdentity hqPImpl).1
      have hCoeffEqHu : (h.W.F (p₂.move g.1)).firstMoment = 0 := (h.W.normIdentity hMoveIdentity_3).1
      have hIsUnitEqMapNonunit : radius (h.W.F (p₂.move g.1)) = radius (h.W.F a) := by
        rw [(h.W.normIdentity hMoveIdentity_3).2, PartitionPath.IsFinitelySupportedFiltration.moveEqNorm hDisjointOfSubsetRight (show IsRenaming g.1 from g.2),
          ← (h.W.normIdentity hDisjointOfSubsetRight).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', hIrreducibleIdentity.add hp₃' hDisjointIdentity_2, Finset.disjoint_union_left.mpr ⟨hK, hDisjointEqDisjointOfSubsetRight_3⟩, ?_, ?_⟩
      · rw [h.W.add K J' q _ hIrreducibleIdentity hp₃' hDisjointIdentity_2, powEqMatrix, h.W.matrixEqZero_14 hIrreducibleIdentity hp₃' hDisjointIdentity_2, hn, hIsUnitEqMapNonunit]
        push_cast
        ring
      · rw [h.W.add K J' q _ hIrreducibleIdentity hp₃' hDisjointIdentity_2]
        have hiso : ∀ t : ℝ≥0, dist ((h.surjectiveIffValuation p).isUnitIffEval (t • h.W.F q)) ((h.surjectiveIffValuation p).isUnitIffEval (t • h.W.F (p₂.move g.1))) =
            t * dist (h.W.F q) (h.W.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((h.surjectiveIffValuation p).integralIdentityIdentity (h.W.F q) (h.W.F q)).2.2.2.1,
              ((h.surjectiveIffValuation p).integralIdentityIdentity (h.W.F (p₂.move g.1)) (h.W.F q)).2.2.2.1]
            simp
          · have htposImpl : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := h.W.scale t q ht hqPImpl
            have hsuImpl := h.W.scale t (p₂.move g.1) ht hMoveIdentity_3
            have hqs : (q.dilate t).IsFinitelySupportedFiltration := ⟨K, hIrreducibleIdentity.evalIff htposImpl⟩
            have hus : ((p₂.move g.1).dilate t).IsFinitelySupportedFiltration := ⟨J', hp₃'.evalIff htposImpl⟩
            rw [← hsq, ← hsuImpl, hI p _ _ hqs hus, xIdentity_3 (h.W.normIdentity hqs).1,
              xIdentity_3 (h.W.normIdentity hus).1, hsq, hsuImpl, RadialMetricAction.distIdentity]
        have prodMulDistribHprod := addBound_73 (h.surjectiveIffValuation p) hq0Impl hCoeffEqHu hiso hvol
        have hb' : (h.surjectiveIffValuation p).b (h.W.F (p₂.move g.1)) ((h.surjectiveIffValuation p).isUnitIffEval x) = β := by
          rw [hu', GaussianGeometry.arithmeticActionLeftMulMatrix]
          conv_lhs => rw [← hgx, GaussianGeometry.arithmeticActionLeftMulMatrix, TendstoOrderLeOfForallPosLeAddTheory.artinLSeriesEq h p g x,
            TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p g (h.W.F a) ((h.surjectiveIffValuation p).isUnitIffEval x)]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := radius (h.W.F a) * radius x with hc
  have hc0 : 0 ≤ c := mul_nonneg (valueNonneg _) (valueNonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hAddEqLtFloorAddOne : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, hIrreducibleIdentity, -, hn, hb⟩ := key N hN1
  have hq0Impl : (h.W.F q).firstMoment = 0 := (h.W.normIdentity ⟨K, hIrreducibleIdentity⟩).1
  have habs := (h.surjectiveIffValuation p).distBound_13 (h.W.F q) ((h.surjectiveIffValuation p).isUnitIffEval x)
  rw [(h.surjectiveIffValuation p).distIdentity_5, xIdentity_3 hq0Impl, xIdentity_3 hx0] at habs
  have h1 : (N : ℝ) * β ≤ radius (h.W.F q) * radius x := hb.trans (le_abs_self _ |>.trans habs)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (radius (h.W.F q) * radius x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hNpos.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * radius (h.W.F a) ^ 2 * radius x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this hNpos
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at hAddEqLtFloorAddOne
  linarith

theorem valueNonpos_3 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (hZImpl : Indep Z Z') {a : PartitionPath MixedAlphabetIndex} (ha : a.IsFinitelySupportedFiltration) (hu : IsFixedByStabilizer Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedByStabilizer Z' x)
    (hx0 : x.firstMoment = 0) : (h.surjectiveIffValuation p).b (h.W.F a) ((h.surjectiveIffValuation p).isUnitIffEval x) ≤ 0 := by
  classical
  obtain ⟨B, hBZ, hSetoidIdentity_2⟩ := hZImpl.rangeIdentity
  have hon := ExportDependsOnTheory.moveLoc_2 hBZ B.g⁻¹
  have hoff := ExportDependsOnTheory.moveLoc_3 hSetoidIdentity_2 B.g⁻¹
  rw [ExportDependsOnTheory.moveIdentity_10] at hon hoff
  have hDepPos_3 : DependsOn (moveVar B.g⁻¹ Z) (B.I : Set MixedAlphabetIndex) := by
    rw [dependsOnIffElimInr]
    simpa [FamElimInrDepNilData.SetoidKerCondition, FamElimInrDepNilData.existsArithmeticAbelianHeights, FamElimInrDepNilData.cardLeMul, SamplePartition.IsSupportedOn, SamplePartition.tagIdentity_3] using hon
  obtain ⟨J, hJImpl⟩ := hoff.1
  have hSetoidEqBy : outsidePartition B.I ≤ Setoid.ker (moveVar B.g⁻¹ Z') := by
    simpa [FamElimInrDepNilData.LocSetoidCondition, FamElimInrDepNilData.evalEqFderiv, FamElimInrDepNilData.cardLeMul, SamplePartition.tagIdentity_3] using hoff.2
  have hDependsOnIdentity : DependsOn (moveVar B.g⁻¹ Z') ((J \ B.I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro ω ω' hω
    let hSumLeSum : MixedSampleSpace := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : moveVar B.g⁻¹ Z' hSumLeSum = moveVar B.g⁻¹ Z' ω :=
      hSetoidEqBy (show (fun n : {n // n ∉ B.I} => hSumLeSum n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [hSumLeSum, n.2])
    have h2 : moveVar B.g⁻¹ Z' hSumLeSum = moveVar B.g⁻¹ Z' ω' := hJImpl (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [hSumLeSum, hnI]
      · simp only [hSumLeSum, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : RenamingDisjointCondition B.I (B.g⁻¹ • h.W.F a) := (hu.smul B.g⁻¹).renamingZIdentity hDepPos_3
  have hx₁ : RenamingDisjointCondition (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).renamingZIdentity hDependsOnIdentity
  have hF : B.g⁻¹ • h.W.F a = h.W.F (a.move (B.g⁻¹).1) := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ ha]
  rw [hF] at hu₁
  have hMulHeight : (B.g⁻¹ • x).firstMoment = 0 := by rw [(actIndEq (W := h.W) B.g⁻¹ x).2, hx0]
  have hb := valueNonpos_6 hI p Finset.disjoint_sdiff (ha.move (show IsRenaming (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ hMulHeight
  rw [← hF, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, TendstoOrderLeOfForallPosLeAddTheory.artinLSeriesEq h p B.g⁻¹ x,
    TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p B.g⁻¹ (h.W.F a) ((h.surjectiveIffValuation p).isUnitIffEval x)] at hb
  exact hb

end ZeroFreeHalfPlane.Field.QuantitativeImpl
