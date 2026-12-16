module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.RationalBoxSums.ExistsDisjoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

theorem foldrMemK_2 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : Set X} (hK : SmulBoxSpanDisjointUnionRightData K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem pairwiseEqDist {A : ArithmeticGaussianGeometry} {σ : Type} [DecidableEq σ] (L : σ → Finset MixedAlphabetIndex) (y b : σ → A.M.F)
    (hy : ∀ k, RenamingDisjointCondition (L k) (y k)) (hb : ∀ k, RenamingDisjointCondition (L k) (b k)) (hy0 : ∀ k, (y k).firstMoment = 0)
    (hb0Impl : ∀ k, (b k).firstMoment = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, RenamingDisjointCondition (L k) (u k)) →
        (FamElimInrDepNilData.cardLeMul (L j)).subalgebraMvPolynomial A.toGaussianGeometry ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show StepIntegrableCondition _ (L j) ((1 : mixedRenamingGroup)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact RenamingDisjointCondition.existsMvPolynomialAeval (foldrMemK_2 (isClosedInProof _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : SmulBoxSpanDisjointUnionRightData {x : A.M.F | RenamingDisjointCondition (L j) x ∧ x.firstMoment = 0} :=
      ⟨⟨(isClosedInProof _).1.zero, L2Filtration.valueEqZero_6⟩, fun c u hu => ⟨(isClosedInProof _).1.smul c u hu.1, by
        rw [L2Filtration.mulIdentity_2, hu.2, mul_zero]⟩, fun u hu v hvImpl => ⟨(isClosedInProof _).1.box u hu.1 v hvImpl.1, by
        rw [L2Filtration.addIdentity, hu.2, hvImpl.2, add_zero]⟩⟩
    have h := (distIdentity_23 (B := FamElimInrDepNilData.cardLeMul (L j)) hK (fun x hx => ⟨matrixCondition_2 hx.2, LevelLift.subringIff.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, hb0Impl j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : PairMemDomUpperData)

theorem matrixEqZero_30 {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (castAddInProof : (MixedSampleSpace → Γ) → w.A.M.F) (hBj : Eqv castAddInProof)
    (castAddInProof_8 : ∀ X, IsUniformLocal X → (castAddInProof X).firstMoment = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω))
    (I : Fin N → Finset MixedAlphabetIndex) (hIn : ∀ i, DependsOn (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (castAddInProof (elimInProof_4 i)) ≤ ε') ∧
      dist (boxSum Finset.univ y) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, IsFixedByStabilizer (pairVariables (elimInProof_4 j) (submoduleInProof_680 j)) u → conePairing (y i) u = 0 := by
  classical
  obtain ⟨hIndepEqAlgebraicIndependent, -⟩ := (iffCardSubmoduleIndep (E := fun i => pairVariables (elimInProof_4 i) (submoduleInProof_680 i))).mp hU
  have hXLeExp : ∀ i, IsUniformLocal (elimInProof_4 i) := fun i => (indepIff.mp (hIndepEqAlgebraicIndependent i)).1
  have hDerivativeIdentity_3 : ∀ i, DependsOn (elimInProof_4 i) (I i : Set MixedAlphabetIndex) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose y0Impl elimInProof_176 elimInProof_177 using fun i => hy₀ (elimInProof_4 i) (hXLeExp i)
  choose K hK using fun i => existsImpSubsetRfl (elimInProof_176 i).fin
  obtain ⟨g, J, hgJ, hJJ⟩ := existsDisjoint_2 Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have hIall : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (hgJ i (Finset.mem_univ i)).2).2).mono_right (hIall j)
  have hELeJ : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have hAevalIdentity_4 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (hgJ i (Finset.mem_univ i)).1.renaming.1
  have hLocEqElim : ∀ i, moveVar (g i) (elimInProof_4 i) = elimInProof_4 i := fun i => Renaming.zIdentity_2 (hAevalIdentity_4 i) (hELeJ i) (hDerivativeIdentity_3 i)
  have hBg : ∀ i, g i • castAddInProof (elimInProof_4 i) = castAddInProof (elimInProof_4 i) := fun i => by rw [hBj (g i) (elimInProof_4 i) (hXLeExp i), hLocEqElim i]
  have hyL : ∀ i, RenamingDisjointCondition (I i ∪ J i) (g i • y0Impl i) := fun i =>
    RenamingDisjointCondition.elimNeZero ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (hgJ i (Finset.mem_univ i)).1 (hELeJ i).symm
  have hAlgebraMapIdentity_8 : ∀ i, RenamingDisjointCondition (I i ∪ J i) (castAddInProof (elimInProof_4 i)) := fun i =>
    (hBj.aevalEqU (hXLeExp i)).renamingZIdentity ((hDerivativeIdentity_3 i).mono (by exact_mod_cast Finset.subset_union_left))
  have hlength : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, hJJ i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have distInProof_13 : ∀ i, dist (g i • y0Impl i) (castAddInProof (elimInProof_4 i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact elimInProof_177 i
  refine ⟨fun i => g i • y0Impl i, fun i => IsRat.g w.bGt (elimInProof_176 i) (g i), distInProof_13, ?_, ?_⟩
  · have hsq := pairwiseEqDist (fun i => I i ∪ J i) (fun i => g i • y0Impl i) (fun i => castAddInProof (elimInProof_4 i)) hyL hAlgebraMapIdentity_8
      (fun i => (IsRat.g w.bGt (elimInProof_176 i) (g i)).mean) (fun i => castAddInProof_8 _ (hXLeExp i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hlength hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • y0Impl k) (castAddInProof (elimInProof_4 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • y0Impl k) (castAddInProof (elimInProof_4 k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (distInProof_13 i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (distInProof_13 ⟨0, hN⟩)
    have h2 : dist (boxSum Finset.univ fun i => g i • y0Impl i) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (boxSum Finset.univ fun i => g i • y0Impl i) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact matrixEqZero_6 ((hlength hij).mono_right Finset.subset_union_left) (matrixCondition_2 (IsRat.g w.bGt (elimInProof_176 i) (g i)).mean)
      (hyL i) (hu.renamingZIdentity (hIn j))

end ZeroFreeHalfPlane
