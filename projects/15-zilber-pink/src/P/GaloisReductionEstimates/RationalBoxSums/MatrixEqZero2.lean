module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.RationalBoxSums.ExistsDisjoint
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairwiseOfForallNeUnionSdiffSelfEqTheory

theorem memRestrictTotalDegree {R : Type} [CommRing R] {M : SubmoduleSystem R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : SubmoduleSystem.GeneratedBy 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem existsImpSubsetRfl (h : Ext L) {y : h.W.M.F} (hy : h.RangeStepCondition y) : ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I y := by
  classical
  let f : h.W.M.Sub Unit → Finset MixedAlphabetIndex := fun S =>
    if hS : h.W.IsStepGenerated S then (existsSubmoduleSystem (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, moveIdentity_3 fun t => FiniteMassSubmoduleSystem.aMembership_7 ?_⟩
  have hw : h.W.IsStepGenerated (y.step t) := hy.2 t
  have hf : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (existsSubmoduleSystem (W := h.W) hw).choose_spec
  exact memRestrictTotalDegree (moveSubset (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem matrixEqZero_72 (h : Ext L) {a : h.W.M.F} (ha : IsPolarToInvariants a) (c : h.W.M.F) : conePairing (polynomialIff a) (polynomialIff c) = 0 := by
  rw [← h.matrixIdentity_226 a (polynomialIff c) (h.polynomialIffIdentity_3 c c 0 1).1]
  exact (h.matrixConditionIffPolynomialIff a).1 ha _ (h.polynomialIffIdentity_3 c c 0 1).1

theorem distIdentity_47 (h : Ext L) {I J : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') (hu : RenamingDisjointCondition J u) (hu' : RenamingDisjointCondition J u') (hN : IsPolarToInvariants x) (hN' : IsPolarToInvariants x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.infinitePlaceEqZero I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.infinitePlaceEqZero I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have e3Impl := (h.infinitePlaceEqZero I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [matrixEqZero_72 h hN, matrixEqZero_72 h hN', add_zero] at e1 e2 e3Impl
  rw [integrableOnEqIoi (x ⊞₂ u), integrableOnEqIoi x x', integrableOnEqIoi u u', ← matrixEqPow (x ⊞₂ u), ← matrixEqPow (x' ⊞₂ u'),
    ← matrixEqPow x, ← matrixEqPow x', ← matrixEqPow u, ← matrixEqPow u', e1, e2, e3Impl]
  ring

theorem distBound_49 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

end PairwiseOfForallNeUnionSdiffSelfEqTheory

theorem pairwiseEqDist {h : SubmoduleMaskElimMaskData L} {σ : Type} [DecidableEq σ] (addSubgroupInProof : σ → Finset MixedAlphabetIndex) (y b : σ → h.W.M.F)
    (hy : ∀ k, RenamingDisjointCondition (addSubgroupInProof k) (y k)) (hb : ∀ k, RenamingDisjointCondition (addSubgroupInProof k) (b k)) (hy0 : ∀ k, IsPolarToInvariants (y k))
    (hb0Impl : ∀ k, IsPolarToInvariants (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (addSubgroupInProof a) (addSubgroupInProof c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (addSubgroupInProof j) (l.toFinset.biUnion addSubgroupInProof) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, RenamingDisjointCondition (addSubgroupInProof k) (u k)) →
        RenamingDisjointCondition (l.toFinset.biUnion addSubgroupInProof) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      ZeroFreeHalfPlane.foldrMemK_2 (isClosedInProof _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem addSubgroupInProof (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact PairwiseOfForallNeUnionSdiffSelfEqTheory.distIdentity_47 h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (hb0Impl j)

variable (w : PairMemDomUpperData L)

theorem matrixEqZero_30 {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (castAddInProof : (MixedSampleSpace → Γ) → w.W.M.F) (hBj : Eqv castAddInProof)
    (castAddInProof_8 : ∀ X, IsUniformLocal X → IsPolarToInvariants (castAddInProof X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε' ∧ radius (polynomialIff y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω))
    (I : Fin N → Finset MixedAlphabetIndex) (hIn : ∀ i, DependsOn (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (castAddInProof (elimInProof_4 i)) ≤ ε') ∧
      (∀ i, radius (polynomialIff (y i)) ≤ δ) ∧
      dist (boxSum Finset.univ y) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, IsPolarToInvariants u → IsFixedByStabilizer (pairVariables (elimInProof_4 j) (submoduleInProof_680 j)) u → conePairing (y i) u = 0 := by
  classical
  obtain ⟨hIndepEqAlgebraicIndependent, -⟩ := (iffCardSubmoduleIndep (E := fun i => pairVariables (elimInProof_4 i) (submoduleInProof_680 i))).mp hU
  have hXLeExp : ∀ i, IsUniformLocal (elimInProof_4 i) := fun i => (indepIff.mp (hIndepEqAlgebraicIndependent i)).1
  have hDerivativeIdentity_3 : ∀ i, DependsOn (elimInProof_4 i) (I i : Set MixedAlphabetIndex) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose y0Impl elimInProof_176 elimInProof_177 elimInProof_183 using fun i => hy₀ (elimInProof_4 i) (hXLeExp i)
  choose K hK using fun i => PairwiseOfForallNeUnionSdiffSelfEqTheory.existsImpSubsetRfl w.toExt (elimInProof_176 i).fin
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
  have hyp : ∀ i, polynomialIff (g i • y0Impl i) = polynomialIff (y0Impl i) := fun i => (polynomialIffIdentity (g i) (y0Impl i)).1
  have hB0 : ∀ i, IsPolarToInvariants (castAddInProof (elimInProof_4 i)) := fun i => castAddInProof_8 _ (hXLeExp i)
  have hUnivEqLog : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • y0Impl i, fun i => PairMemDomUpperData.IsRat.g w (elimInProof_176 i) (g i), distInProof_13, fun i => (hyp i) ▸ elimInProof_183 i, ?_, ?_⟩
  · have h1 : dist (boxSum Finset.univ fun i => g i • y0Impl i) (boxSum Finset.univ fun i => w.matrixInProof_12 (g i • y0Impl i)) ≤
        N * δ := by
      refine (PairwiseOfForallNeUnionSdiffSelfEqTheory.distBound_49 _ _ _).trans ?_
      rw [hUnivEqLog]
      have : ∀ i, dist (g i • y0Impl i) (w.matrixInProof_12 (g i • y0Impl i)) ≤ δ := fun i => by
        rw [dist_comm, (w.matrixConditionEqMatrix (g i • y0Impl i)).2.2, hyp i]; exact elimInProof_183 i
      calc ∑ i, dist (g i • y0Impl i) (w.matrixInProof_12 (g i • y0Impl i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := pairwiseEqDist (h := w.toSubmoduleMaskElimMaskData) (fun i => I i ∪ J i) (fun i => w.matrixInProof_12 (g i • y0Impl i))
      (fun i => castAddInProof (elimInProof_4 i)) (fun i => (w.matrixSubmoduleMatrix (g i • y0Impl i) (I i ∪ J i) (elimInProof_4 i)).1 (hyL i)) hAlgebraMapIdentity_8
      (fun i => (w.matrixConditionEqMatrix (g i • y0Impl i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hlength hac)
    have hrd : ∀ i, dist (w.matrixInProof_12 (g i • y0Impl i)) (castAddInProof (elimInProof_4 i)) ≤ ε' := fun i => by
      calc dist (w.matrixInProof_12 (g i • y0Impl i)) (castAddInProof (elimInProof_4 i)) = dist (w.matrixInProof_12 (g i • y0Impl i)) (w.matrixInProof_12 (castAddInProof (elimInProof_4 i))) := by
            rw [w.matrixEqX_2 _ (hB0 i)]
        _ ≤ dist (g i • y0Impl i) (castAddInProof (elimInProof_4 i)) := w.distBound_100 _ _
        _ ≤ ε' := distInProof_13 i
    have hs : (Finset.univ.toList.map fun k => dist (w.matrixInProof_12 (g k • y0Impl k)) (castAddInProof (elimInProof_4 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [hUnivEqLog]
      calc ∑ i, dist (w.matrixInProof_12 (g i • y0Impl i)) (castAddInProof (elimInProof_4 i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (distInProof_13 ⟨0, hN⟩)
    have hDistBound_16 : dist (boxSum Finset.univ fun i => w.matrixInProof_12 (g i • y0Impl i)) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (boxSum Finset.univ fun i => w.matrixInProof_12 (g i • y0Impl i)) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' hDistBound_16 (by positivity) |>.2
    linarith [dist_triangle (boxSum Finset.univ fun i => g i • y0Impl i)
      (boxSum Finset.univ fun i => w.matrixInProof_12 (g i • y0Impl i)) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i))]
  · intro i j hij u hu hfix
    have hIntegrableIdentity : RenamingDisjointCondition (I j) u := hfix.renamingZIdentity (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (hlength hij).mono_right Finset.subset_union_left
    rw [(w.infinitePlaceEqZero (I i ∪ J i) (I j) hd (g i • y0Impl i) 0 u 0 (hyL i) (isClosedInProof _).1.zero hIntegrableIdentity
      (isClosedInProof _).1.zero).2.1, matrixIdentity (polynomialIff (g i • y0Impl i)) (polynomialIff u)]
    exact PairwiseOfForallNeUnionSdiffSelfEqTheory.matrixEqZero_72 w.toExt hu _

end ZeroFreeHalfPlane.Field.QuantitativeImpl
