module

public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem isRatLeCard {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (castAddInProof : ∀ b, (MixedSampleSpace → Γ b) → w.W.M.F) (hBj : ∀ b, Eqv (castAddInProof b)) (castAddInProof_8 : ∀ b X, IsUniformLocal X → IsPolarToInvariants (castAddInProof b X))
    {R δ : ℝ} (D e : β → ℝ) (elimInProof_4 : ∀ b, MixedSampleSpace → Γ b) (hXLeExp : ∀ b, IsUniformLocal (elimInProof_4 b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (castAddInProof b (elimInProof_4 b)) ≤ e b ∧ radius (polynomialIff y₀) ≤ δ)
    (I : β → Finset MixedAlphabetIndex) (hDerivativeIdentity_3 : ∀ b, DependsOn (elimInProof_4 b) (I b : Set MixedAlphabetIndex))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (boxSum Finset.univ y) (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose y0Impl elimInProof_176 elimInProof_177 elimInProof_183 using hy₀
  choose K hK using fun b => PairwiseOfForallNeUnionSdiffSelfEqTheory.existsImpSubsetRfl w.toExt (elimInProof_176 b).fin
  obtain ⟨g, J, hgJ, hJJ⟩ := existsDisjoint_2 Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have hIall : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (hgJ a (Finset.mem_univ a)).2).2).mono_right (hIall c)
  have hELeJ : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have hAevalIdentity_4 : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (hgJ b (Finset.mem_univ b)).1.renaming.1
  have hLocEqElim : ∀ b, moveVar (g b) (elimInProof_4 b) = elimInProof_4 b := fun b => Renaming.zIdentity_2 (hAevalIdentity_4 b) (hELeJ b) (hDerivativeIdentity_3 b)
  have hBg : ∀ b, g b • castAddInProof b (elimInProof_4 b) = castAddInProof b (elimInProof_4 b) := fun b => by
    rw [hBj b (g b) (elimInProof_4 b) (hXLeExp b), hLocEqElim b]
  have hyL : ∀ b, RenamingDisjointCondition (I b ∪ J b) (g b • y0Impl b) := fun b =>
    RenamingDisjointCondition.elimNeZero ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (hgJ b (Finset.mem_univ b)).1 (hELeJ b).symm
  have hAlgebraMapIdentity_8 : ∀ b, RenamingDisjointCondition (I b ∪ J b) (castAddInProof b (elimInProof_4 b)) := fun b =>
    ((hBj b).aevalEqU (hXLeExp b)).renamingZIdentity ((hDerivativeIdentity_3 b).mono (by exact_mod_cast Finset.subset_union_left))
  have hlength : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, hJJ a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have distInProof_13 : ∀ b, dist (g b • y0Impl b) (castAddInProof b (elimInProof_4 b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact elimInProof_177 b
  have hyp : ∀ b, polynomialIff (g b • y0Impl b) = polynomialIff (y0Impl b) := fun b => (polynomialIffIdentity (g b) (y0Impl b)).1
  have hB0 : ∀ b, IsPolarToInvariants (castAddInProof b (elimInProof_4 b)) := fun b => castAddInProof_8 b _ (hXLeExp b)
  have hUnivEqLog : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • y0Impl b, fun b => PairMemDomUpperData.IsRat.g w (elimInProof_176 b) (g b), ?_⟩
  have h1 : dist (boxSum Finset.univ fun b => g b • y0Impl b) (boxSum Finset.univ fun b => w.matrixInProof_12 (g b • y0Impl b)) ≤
      Fintype.card β * δ := by
    refine (PairwiseOfForallNeUnionSdiffSelfEqTheory.distBound_49 _ _ _).trans ?_
    rw [hUnivEqLog]
    have : ∀ b, dist (g b • y0Impl b) (w.matrixInProof_12 (g b • y0Impl b)) ≤ δ := fun b => by
      rw [dist_comm, (w.matrixConditionEqMatrix (g b • y0Impl b)).2.2, hyp b]; exact elimInProof_183 b
    calc ∑ b, dist (g b • y0Impl b) (w.matrixInProof_12 (g b • y0Impl b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := pairwiseEqDist (h := w.toSubmoduleMaskElimMaskData) (fun b => I b ∪ J b) (fun b => w.matrixInProof_12 (g b • y0Impl b))
    (fun b => castAddInProof b (elimInProof_4 b)) (fun b => (w.matrixSubmoduleMatrix (g b • y0Impl b) (I b ∪ J b) (elimInProof_4 b)).1 (hyL b)) hAlgebraMapIdentity_8
    (fun b => (w.matrixConditionEqMatrix (g b • y0Impl b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hlength hac)
  have hrd : ∀ b, dist (w.matrixInProof_12 (g b • y0Impl b)) (castAddInProof b (elimInProof_4 b)) ≤ e b := fun b => by
    calc dist (w.matrixInProof_12 (g b • y0Impl b)) (castAddInProof b (elimInProof_4 b)) = dist (w.matrixInProof_12 (g b • y0Impl b)) (w.matrixInProof_12 (castAddInProof b (elimInProof_4 b))) := by
          rw [w.matrixEqX_2 _ (hB0 b)]
      _ ≤ dist (g b • y0Impl b) (castAddInProof b (elimInProof_4 b)) := w.distBound_100 _ _
      _ ≤ e b := distInProof_13 b
  have hs : ∑ b, dist (w.matrixInProof_12 (g b • y0Impl b)) (castAddInProof b (elimInProof_4 b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have hDistBound_16 : dist (boxSum Finset.univ fun b => w.matrixInProof_12 (g b • y0Impl b)) (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (boxSum Finset.univ fun b => w.matrixInProof_12 (g b • y0Impl b)) (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b)) ^ 2 =
        ∑ b, dist (w.matrixInProof_12 (g b • y0Impl b)) (castAddInProof b (elimInProof_4 b)) ^ 2 := by
      rw [← hUnivEqLog]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (boxSum Finset.univ fun b => w.matrixInProof_12 (g b • y0Impl b)) (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hDistBound_16
  linarith [dist_triangle (boxSum Finset.univ fun b => g b • y0Impl b)
    (boxSum Finset.univ fun b => w.matrixInProof_12 (g b • y0Impl b)) (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b))]

end ArtinLSeries.SubTranscendentalCondition.SigmaMkApplyUnivSigmaUnivTheory
