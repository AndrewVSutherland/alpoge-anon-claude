module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.CoordinateRenamings.ValuationSubringDistCondition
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
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

theorem existsDisjointRenaming_3 {p : PartitionPath MixedAlphabetIndex} {I : Finset MixedAlphabetIndex} (hp : p.IsFiltrationOn I) (J B : Finset MixedAlphabetIndex) (hIB : I ⊆ B) :
    ∃ (g : mixedRenamingGroup) (J' : Finset MixedAlphabetIndex), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).IsFiltrationOn ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := RenamingMemFinsetImageTheory.nIdentity_4 J B
  have hs : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have hAevalIdentity_4 : Renaming (RenamingMemFinsetImageTheory.equivPerm_9 σ hs) (J ∪ J.image σ) := RenamingMemFinsetImageTheory.renamingEquivPerm hs hfix
  refine ⟨⟨RenamingMemFinsetImageTheory.equivPerm_9 σ hs, show IsRenaming _ from ⟨_, hAevalIdentity_4⟩⟩, J.image σ, hd, hAevalIdentity_4, ?_⟩
  have homogeneousComponentMemMove := hp.move (RenamingMemFinsetImageTheory.valuationBoundIdentity_7 hs I) (RenamingMemFinsetImageTheory.moveEqImage hs I)
  refine homogeneousComponentMemMove.elimConditionMonoFinite ?_
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨n, hnI, rfl⟩ := hm
  by_cases realInProof_56 : n ∈ J
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ realInProof_56)
  · have hn' : n ∉ J.image σ := fun h =>
      Finset.disjoint_left.mp hd h (Finset.mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [realInProof_56, hn'])]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI, realInProof_56⟩)

variable {A : ArithmeticGaussianGeometry}

theorem valueNonpos_6 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {I₀ MatrixSuccCondition : Finset MixedAlphabetIndex} (hd : Disjoint I₀ MatrixSuccCondition)
    {p : PartitionPath MixedAlphabetIndex} (hp : p.IsFinitelySupportedFiltration) (hu : RenamingDisjointCondition I₀ (A.F p)) {x : A.M.F} (hx : RenamingDisjointCondition MatrixSuccCondition x)
    (hx0 : x.firstMoment = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).isUnitIffEval x) ≤ 0 := by
  obtain ⟨I, hpI⟩ := hp
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := existsDisjointRenaming_3 hpI (I \ I₀) (I ∪ I₀ ∪ MatrixSuccCondition) (fun n hn => by simp [hn])
  have hDisjointEqDisjointOfSubsetRight : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hDisjointEqDisjointOfSubsetRight_2 : Disjoint T' MatrixSuccCondition := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : A.F (p.move g₀.1) = A.F p := by
    have h1 : g₀ • A.F p = A.F p :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hDisjointEqDisjointOfSubsetRight.symm⟩)
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ ⟨I, hpI⟩] at h1
    exact h1
  set p₂ := p.move g₀.1 with moveInProof_10
  set I₂ := (I \ (I \ I₀)) ∪ T' with disjointOfSubsetRight
  have hI₂ : Disjoint I₂ MatrixSuccCondition := by
    refine Finset.disjoint_union_left.mpr ⟨?_, hDisjointEqDisjointOfSubsetRight_2⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have hDisjointOfSubsetRight : p₂.IsFinitelySupportedFiltration := ⟨I₂, hp₂⟩
  have hvol : (A.pl ℓ).integralIdentity ((A.pl ℓ).isUnitIffEval x) = 0 := ((A.pl ℓ).integralIdentityIdentity x x).2.1
  set β := (A.pl ℓ).b (A.F p) ((A.pl ℓ).isUnitIffEval x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : PartitionPath MixedAlphabetIndex) (K : Finset MixedAlphabetIndex), q.IsFiltrationOn K ∧ Disjoint K MatrixSuccCondition ∧
      radius (A.F q) ^ 2 = N * radius (A.F p) ^ 2 ∧ (N : ℝ) * β ≤ (A.pl ℓ).b (A.F q) ((A.pl ℓ).isUnitIffEval x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, hIrreducibleIdentity, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := existsDisjointRenaming_3 hp₂ I₂ (I₂ ∪ K ∪ MatrixSuccCondition) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).IsFiltrationOn J' := hp₃.elimConditionMonoFinite (by intro n hn; simp at hn ⊢; tauto)
      have hDisjointEqDisjointOfSubsetRight_3 : Disjoint J' MatrixSuccCondition := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have hDisjointIdentity_2 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, hDisjointEqDisjointOfSubsetRight_3.symm⟩)
      have hu' : A.F (p₂.move g.1) = g • A.F p := by
        rw [← hF, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ hDisjointOfSubsetRight]
      have hqPImpl : q.IsFinitelySupportedFiltration := ⟨K, hIrreducibleIdentity⟩
      have hMoveIdentity_3 : (p₂.move g.1).IsFinitelySupportedFiltration := ⟨J', hp₃'⟩
      have hq0Impl : (A.F q).firstMoment = 0 := (A.toGaussianGeometry.normIdentity hqPImpl).1
      have hCoeffEqHu : (A.F (p₂.move g.1)).firstMoment = 0 := (A.toGaussianGeometry.normIdentity hMoveIdentity_3).1
      have hIsUnitEqMapNonunit : radius (A.F (p₂.move g.1)) = radius (A.F p) := by
        rw [(A.toGaussianGeometry.normIdentity hMoveIdentity_3).2, PartitionPath.IsFinitelySupportedFiltration.moveEqNorm hDisjointOfSubsetRight (show IsRenaming g.1 from g.2),
          ← (A.toGaussianGeometry.normIdentity hDisjointOfSubsetRight).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', hIrreducibleIdentity.add hp₃' hDisjointIdentity_2, Finset.disjoint_union_left.mpr ⟨hK, hDisjointEqDisjointOfSubsetRight_3⟩, ?_, ?_⟩
      · rw [A.toGaussianGeometry.add K J' q _ hIrreducibleIdentity hp₃' hDisjointIdentity_2, powEqMatrix, A.toGaussianGeometry.matrixEqZero_14 hIrreducibleIdentity hp₃' hDisjointIdentity_2, hn,
          hIsUnitEqMapNonunit]
        push_cast
        ring
      · rw [A.toGaussianGeometry.add K J' q _ hIrreducibleIdentity hp₃' hDisjointIdentity_2]
        have hiso : ∀ t : ℝ≥0, dist ((A.pl ℓ).isUnitIffEval (t • A.F q)) ((A.pl ℓ).isUnitIffEval (t • A.F (p₂.move g.1))) =
            t * dist (A.F q) (A.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((A.pl ℓ).integralIdentityIdentity (A.F q) (A.F q)).2.2.2.1,
              ((A.pl ℓ).integralIdentityIdentity (A.F (p₂.move g.1)) (A.F q)).2.2.2.1]
            simp
          · have htposImpl : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := A.toGaussianGeometry.scale t q ht hqPImpl
            have hsuImpl := A.toGaussianGeometry.scale t (p₂.move g.1) ht hMoveIdentity_3
            have hqs : (q.dilate t).IsFinitelySupportedFiltration := ⟨K, hIrreducibleIdentity.evalIff htposImpl⟩
            have hus : ((p₂.move g.1).dilate t).IsFinitelySupportedFiltration := ⟨J', hp₃'.evalIff htposImpl⟩
            rw [← hsq, ← hsuImpl, hI ℓ _ _ hqs hus, xIdentity_3 (A.toGaussianGeometry.normIdentity hqs).1,
              xIdentity_3 (A.toGaussianGeometry.normIdentity hus).1, hsq, hsuImpl, RadialMetricAction.distIdentity]
        have prodMulDistribHprod := addBound_73 (A.pl ℓ) hq0Impl hCoeffEqHu hiso hvol
        have hb' : (A.pl ℓ).b (A.F (p₂.move g.1)) ((A.pl ℓ).isUnitIffEval x) = β := by
          have e1 := (ArithmeticGaussianGeometry.placeEq (A := A) ℓ g x (A.F p) ((A.pl ℓ).isUnitIffEval x))
          rw [hu', GaussianGeometry.arithmeticActionLeftMulMatrix]
          conv_lhs => rw [← hgx, GaussianGeometry.arithmeticActionLeftMulMatrix, e1.1, e1.2]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := radius (A.F p) * radius x with hc
  have hc0 : 0 ≤ c := mul_nonneg (valueNonneg _) (valueNonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hAddEqLtFloorAddOne : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, hIrreducibleIdentity, -, hn, hb⟩ := key N hN1
  have hq0Impl : (A.F q).firstMoment = 0 := (A.toGaussianGeometry.normIdentity ⟨K, hIrreducibleIdentity⟩).1
  have habs := (A.pl ℓ).distBound_13 (A.F q) ((A.pl ℓ).isUnitIffEval x)
  rw [(A.pl ℓ).distIdentity_5, xIdentity_3 hq0Impl, xIdentity_3 hx0] at habs
  have h1 : (N : ℝ) * β ≤ radius (A.F q) * radius x := hb.trans (le_abs_self _ |>.trans habs)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (radius (A.F q) * radius x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hNpos.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * radius (A.F p) ^ 2 * radius x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this hNpos
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at hAddEqLtFloorAddOne
  linarith

theorem valueNonpos_3 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (hZImpl : Indep Z Z') {p : PartitionPath MixedAlphabetIndex} (hp : p.IsFinitelySupportedFiltration) (hu : IsFixedByStabilizer Z (A.F p)) {x : A.M.F} (hx : IsFixedByStabilizer Z' x)
    (hx0 : x.firstMoment = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).isUnitIffEval x) ≤ 0 := by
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
  have hu₁ : RenamingDisjointCondition B.I (B.g⁻¹ • A.F p) := (hu.smul B.g⁻¹).renamingZIdentity hDepPos_3
  have hx₁ : RenamingDisjointCondition (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).renamingZIdentity hDependsOnIdentity
  have hF : B.g⁻¹ • A.F p = A.F (p.move (B.g⁻¹).1) := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ hp]
  rw [hF] at hu₁
  have hMulHeight : (B.g⁻¹ • x).firstMoment = 0 := by rw [(actIndEq (W := A.toGaussianGeometry) B.g⁻¹ x).2, hx0]
  have hb := valueNonpos_6 hI ℓ Finset.disjoint_sdiff (hp.move (show IsRenaming (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ hMulHeight
  rw [← hF, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, (ArithmeticGaussianGeometry.placeEq (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).isUnitIffEval x)).1,
    (ArithmeticGaussianGeometry.placeEq (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).isUnitIffEval x)).2] at hb
  exact hb

end ZeroFreeHalfPlane
