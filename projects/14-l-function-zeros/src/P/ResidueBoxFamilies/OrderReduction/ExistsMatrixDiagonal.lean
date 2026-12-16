module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.DistIdentity
public import P.ResidueBoxFamilies.OrderReduction.SubmoduleSystemStep
public import P.ResidueBoxFamilies.OrderReduction.ExpIdentity
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ElimInr
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseDisjointTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distIdentity_180 (g : mixedRenamingGroup) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [ArithmeticProofFramework.GaussianGeometry.arithmeticActionLeftMulMatrix, ArithmeticProofFramework.GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact (w.A.toGaussianGeometry.isometryInProof_2 g).dist_eq a b

theorem dependsOnLoc {Δ : Type} {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : EquivPermCondition g I I') {Z : MixedSampleSpace → Δ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) : DependsOn (moveVar g Z) (I' : Set MixedAlphabetIndex) := by
  obtain ⟨τ, hτ, -, himgImpl, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply hZImpl
  intro n hn
  rw [ExportDependsOnTheory.equivPermIdentity, ExportDependsOnTheory.equivPermIdentity]
  apply hω
  rw [← himgImpl, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem stepConditionFoldr {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, StepCondition (u i) R) :
    ∀ l : List σ, StepCondition ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.aevalIff w.bGt).range
  | a :: l => by
    have := StepCondition.box (h a) (stepConditionFoldr u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem matrixConditionFoldr {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).firstMoment = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact L2Filtration.valueEqZero_6
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [L2Filtration.addIdentity, h a, matrixConditionFoldr u h l, add_zero]

theorem stepConditionEqDist {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R D o : ℝ} {N : ℕ} {X : MixedSampleSpace → (Fin N → Γ)}
    (hX : IsUniformLocal X) {J : Fin N → Finset MixedAlphabetIndex} (hJImpl : Pairwise fun i j => Disjoint (J i) (J j))
    (hLogLeAbcStatement : ∀ i, DependsOn (fun ω => X ω i) (J i : Set MixedAlphabetIndex)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    StepCondition (boxSum Finset.univ u) (N * R) ∧ (boxSum Finset.univ u).firstMoment = 0 ∧
      dist (boxSum Finset.univ u) ((FamImpl.productSubmodules fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(boxSum Finset.univ u).rankMeasure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).rankMeasure := by
  have hU := (iffCardSubmoduleIndep (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, matrixConditionFoldr u (fun i => (hu i).mean) _, ?_,
    PairwiseNodupToListTheory.expIdentity_109 hJImpl (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := stepConditionFoldr u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, RenamingDisjointCondition (J i) (u i) ∧ (u i).firstMoment = 0 :=
      fun i => ⟨moveIdentity_3 fun a => FiniteMassSubmoduleSystem.aMembership_7 (hw i a), (hu i).mean⟩
    have hx' : ∀ i, RenamingDisjointCondition (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).firstMoment = 0 := fun i =>
      ⟨IsFixedByStabilizer.renamingZIdentity (fun g hg => y.fix _ (hU.1 i) g hg) (hLogLeAbcStatement i), y.mean _ (hU.1 i)⟩
    have hb := PairwiseNodupToListTheory.distIdentity_97 hJImpl hx hx'
    change dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem existsMatrixDiagonal {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R D o : ℝ} (h : RationalPointInProof y R D o) (N : ℕ)
    (X₀ : MixedSampleSpace → (Fin N → Γ)) (hValuationIdentity_3 : IsUniformLocal X₀) :
    ∃ X : MixedSampleSpace → (Fin N → Γ), IsUniformLocal X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, radius (u i) ≤ submoduleInProof_46 y + o) ∧ StepCondition (boxSum Finset.univ u) (N * R) ∧
      (boxSum Finset.univ u).firstMoment = 0 ∧
      dist (boxSum Finset.univ u) ((FamImpl.productSubmodules fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(boxSum Finset.univ u).rankMeasure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).rankMeasure := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, expInProof_158⟩ := stepConditionEqDist (y := y) (R := R) (D := D) (o := o) hValuationIdentity_3
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, hValuationIdentity_3, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, expInProof_158⟩
  · have hU := (iffCardSubmoduleIndep (E := fun i ω => X₀ ω i)).1 hValuationIdentity_3
    have hX₁ : IsUniformLocal fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, minimalPeriodInProof, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := minimalPeriodInProof.fin.existsElimInrSubring
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, hJImpl⟩ := ILeSqrtOfSqLeTheory.disjointGt (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have hZImpl : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have hLogLeAbcStatement : ∀ i : Fin N, DependsOn (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set MixedAlphabetIndex) :=
      fun i => dependsOnLoc (hσ i) hZImpl
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => hJImpl (Fin.val_injective.ne hij)
    have hX : IsUniformLocal fun ω (i : Fin N) => moveVar (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (iffCardSubmoduleIndep (E := fun (i : Fin N) => moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.locInProof (σ i), ExportDependsOnTheory.keyInductionOn hLogLeAbcStatement hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (moveVar (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, distIdentity_180]
      exact hd₀
    obtain ⟨hR, hm, hd, expInProof_158⟩ := stepConditionEqDist hX hJ' hLogLeAbcStatement (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.bGt minimalPeriodInProof (σ i)) (fun i => PairwiseNodupToListTheory.submoduleSystemStep (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.bGt minimalPeriodInProof (σ i), hdist, fun i => ?_, hR, hm, hd, expInProof_158⟩
    have h0 : radius (σ i • u₀) = radius u₀ := by
      have e := distIdentity_180 (w := w) (σ i) u₀ 0
      rw [ArithmeticProofFramework.ResidueGeometry.valueEqZero_4] at e
      simpa only [radius] using e
    rw [h0, FamilyOperations.submoduleIdentity_5 y _ hX₁]
    simp only [radius]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end ArtinLSeries.PairwiseDisjointTheory
