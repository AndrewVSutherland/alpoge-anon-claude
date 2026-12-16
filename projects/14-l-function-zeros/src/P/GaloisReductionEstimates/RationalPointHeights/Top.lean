module
public import P.GaloisReductionEstimates.RationalPointHeights.KeepMemUnionRight

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinLSeries.FamilyOperations.RenamingPermTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

section Metric

variable {X : Type} [MetricSpace X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]

theorem distIdentity_183 (c : mixedRenamingGroup) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem distBound_293 (ς b : mixedRenamingGroup) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, distIdentity_183]; ring

theorem distBound_262 (π c : mixedRenamingGroup) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, distIdentity_183]; ring

end Metric

section DependsOnMeasureCondition

def top (F : Finset MixedAlphabetIndex) : ℕ := F.sup (fun m : MixedAlphabetIndex => m.2) + 1

theorem nNotMemF_2 {F : Finset MixedAlphabetIndex} {n : MixedAlphabetIndex} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : MixedAlphabetIndex => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def topEquivFin (F : Finset MixedAlphabetIndex) (s : ℕ) (α : G) : MixedAlphabetIndex := (s, top F + (Fintype.equivFin G α : ℕ))

def univImage_35 (G : Type) [Fintype G] (F : Finset MixedAlphabetIndex) (s : ℕ) : Finset MixedAlphabetIndex :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : MixedAlphabetIndex)

def lab (F : Finset MixedAlphabetIndex) (n : MixedAlphabetIndex) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem labIdentity_27 (F : Finset MixedAlphabetIndex) (s : ℕ) (α : G) : lab F (topEquivFin F s α) = α := by
  unfold lab topEquivFin
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem univImageMembership_9 (F : Finset MixedAlphabetIndex) (s : ℕ) (α : G) : topEquivFin F s α ∈ univImage_35 G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem fNotMem (F : Finset MixedAlphabetIndex) (s : ℕ) (α : G) : topEquivFin F s α ∉ F :=
  nNotMemF_2 (by simp [topEquivFin])

omit [AddCommGroup G] in
theorem nIdentity_37 {F : Finset MixedAlphabetIndex} {s : ℕ} {n : MixedAlphabetIndex} (h : n ∈ univImage_35 G F s) : ∃ α : G, topEquivFin F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem nNotMemF {F : Finset MixedAlphabetIndex} {s : ℕ} {n : MixedAlphabetIndex} (h : n ∈ univImage_35 G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := nIdentity_37 h
  exact fNotMem F s α

omit [AddCommGroup G] in
theorem sizeEqAdd_3 {F : Finset MixedAlphabetIndex} {s : ℕ} {n : MixedAlphabetIndex} (h : n ∈ univImage_35 G F s) : CoordinateAlphabet.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := nIdentity_37 h
  rfl

end DependsOnMeasureCondition

section ValuationFilterCondition

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset MixedAlphabetIndex) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def sizeInProof_14 (n : MixedAlphabetIndex) (hn : CoordinateAlphabet.size n = s + 2) : Fin (CoordinateAlphabet.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def sizeInProof_5 (ω : MixedSampleSpace) (α : G) : Q := sizeInProof_14 s hs (topEquivFin F s α) rfl (ω (topEquivFin F s α))

def equivPerm_18 (x : G) (n : MixedAlphabetIndex) : Equiv.Perm (Fin (CoordinateAlphabet.size n)) :=
  if h : n ∈ univImage_35 G F s then (sizeInProof_14 s hs n (sizeEqAdd_3 h)).symm.permCongr (Equiv.mulRight (hf (x - lab F n)))
  else 1

theorem equivPermEqOne (x : G) {n : MixedAlphabetIndex} (h : n ∉ univImage_35 G F s) : equivPerm_18 F s hs hf x n = 1 := dif_neg h

def mvPolynomialDvdAeval (a : MixedSampleSpace → G) (ha : ∀ ω ω', (∀ n ∉ univImage_35 G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm MixedSampleSpace :=
  padicIntDistinct (univImage_35 G F s) (fun ω => equivPerm_18 F s hs hf (a ω)) (fun _ _ hn => equivPermEqOne F s hs hf _ hn)
    (fun ω ω' h => congrArg (equivPerm_18 F s hs hf) (ha ω ω' h))

variable {a : MixedSampleSpace → G} {ha : ∀ ω ω', (∀ n ∉ univImage_35 G F s, ω n = ω' n) → a ω = a ω'}

theorem submoduleSubfieldIdentity (ω : MixedSampleSpace) (n : MixedAlphabetIndex) : mvPolynomialDvdAeval F s hs hf a ha ω n = equivPerm_18 F s hs hf (a ω) n (ω n) := rfl

theorem equivPermIdentity_16 (ω : MixedSampleSpace) (n : MixedAlphabetIndex) :
    (mvPolynomialDvdAeval F s hs hf a ha).symm ω n = (equivPerm_18 F s hs hf (a ω) n).symm (ω n) := rfl

theorem artinLSeriesEq_19 (ω : MixedSampleSpace) {n : MixedAlphabetIndex} (h : n ∉ univImage_35 G F s) : mvPolynomialDvdAeval F s hs hf a ha ω n = ω n :=
  artinLSeriesEq_5 ω h

theorem sizeIdentity_21 (ω : MixedSampleSpace) (α : G) :
    sizeInProof_5 F s hs (mvPolynomialDvdAeval F s hs hf a ha ω) α = sizeInProof_5 F s hs ω α * hf (a ω - α) := by
  simp only [sizeInProof_5, submoduleSubfieldIdentity, equivPerm_18, dif_pos (univImageMembership_9 F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, labIdentity_27]

theorem sizeInProof_15 {ω ω' : MixedSampleSpace} (h : ∀ n ∈ univImage_35 G F s, ω n = ω' n) : sizeInProof_5 (G := G) F s hs ω = sizeInProof_5 F s hs ω' := by
  funext α
  unfold sizeInProof_5
  rw [h _ (univImageMembership_9 F s α)]

end ValuationFilterCondition

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem injectiveIdentity_3 {I J I' : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) (disjointInProof_23 : Disjoint I I') (disjointInProof_25 : Disjoint J I')
    {T : MixedSampleSpace → Γ} (hT : (FamElimInrDepNilData.cardLeMul I).Is T) {A : MixedSampleSpace → G} (dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : mixedRenamingGroup} (renamingInProof_10 : Renaming ς.1 (I ∪ J))
    (hLocEqAdd_2 : moveVar ς A = fun ω => A ω + ι (T ω)) {g : mixedRenamingGroup} (hg : RenamingKeepKeepData g I I') :
    ∃ π b : mixedRenamingGroup, (∃ S : Finset MixedAlphabetIndex, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset MixedAlphabetIndex, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (SizeCarrier_4 I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (SizeCarrier_4 I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.submoduleSizeIdentity_17, Subsingleton.elim (sumMemSubmodule_2 hg ω) 1]
      exact submoduleSizeIdentity_12 I' ω
    refine ⟨1, 1, ⟨∅, Renaming.ackMembership _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.ackMembership _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (SizeCarrier_4 I')) :=
    ⟨Fintype.card (Equiv.Perm (SizeCarrier_4 I')) - 2, by omega⟩
  set F : Finset MixedAlphabetIndex := I ∪ J ∪ I'
  set K : Finset MixedAlphabetIndex := univImage_35 G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => nNotMemF hn (by simp [F, h])
  have hMulNonneg_4 : ∀ n ∈ K, n ∉ J := fun n hn h => nNotMemF hn (by simp [F, h])
  have hRenaming_2 : ∀ n ∈ K, n ∉ I' := fun n hn h => nNotMemF hn (by simp [F, h])
  have adicAbvInProof : DependsOn T (I : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hT
  have hkerImpl : Setoid.ker T = coordinatePartition I := ExportDependsOnTheory.setoidIff.1 hT
  let hf : G → Equiv.Perm (SizeCarrier_4 I') := fun x => if h : ∃ ω, ι (T ω) = x then sumMemSubmodule_2 hg h.choose else 1
  have matrixIdentity_215 : ∀ ω, hf (ι (T ω)) = sumMemSubmodule_2 hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.algEq
    have e : T hex.choose = T ω := hι hex.choose_spec
    have hfnImpl : (coordinatePartition I) hex.choose ω := by
      rw [← hkerImpl]
      exact e
    exact valuationBoundIff.1 hfnImpl
  have hA0Impl : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    dependsOnInProof_17 fun i hi => h i fun hk => hMulNonneg_4 i hk hi
  let a₁ : MixedSampleSpace → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [hA0Impl ω ω' h, adicAbvInProof fun i hi => h i fun hk => hKI i hk hi]
  let β := mvPolynomialDvdAeval F s hs hf A hA0Impl
  let β' := mvPolynomialDvdAeval F s hs hf a₁ hA1
  let Φ : MixedSampleSpace → Equiv.Perm (SizeCarrier_4 I') := fun ω => sizeInProof_5 F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [sizeInProof_15 F s hs fun n hn => h n (hRenaming_2 n hn), dependsOnInProof_17 fun i hi => h i fun hk => Finset.disjoint_left.1 disjointInProof_25 hi hk]
  let π := residualByPow I' Φ hΦ
  have hMulBound_33 : Renaming β (J ∪ K) :=
    renamingInProof_7 Finset.subset_union_right fun ω ω' h =>
      congrArg (equivPerm_18 F s hs hf) (dependsOnInProof_17 fun i hi => h i (Finset.mem_union_left _ hi))
  have hMem_36 : Renaming π (J ∪ K ∪ I') := by
    refine renamingResidualByPow Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [sizeInProof_15 F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      dependsOnInProof_17 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : mixedRenamingGroup := ⟨β, J ∪ K, hMulBound_33⟩
  let hEqInProof_86 : mixedRenamingGroup := ⟨π, J ∪ K ∪ I', hMem_36⟩
  have hDisjointEqDisjointUnionRight_2 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : MixedSampleSpace) (k : MixedAlphabetIndex), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => iffElimCondition.1 (renamingInProof_10.1 x) k hk
    have hoff' : ∀ (x : MixedSampleSpace) (k : MixedAlphabetIndex), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      iffElimCondition.1 (renamingInProof_10.fderivIdentity.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have hNatDegreeNeCastNeZero : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact hMulNonneg_4 n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply artinLSeriesEq_19
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact hMulNonneg_4 k hk' h
      rw [valuationBoundIff.1 (renamingInProof_10.2 _ _ (valuationBoundIff.2 e1)) n hn, Equiv.apply_symm_apply, artinLSeriesEq_19 _ _ _ _ _ hNatDegreeNeCastNeZero]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun hLocEqAdd_2 ω
      rw [hoff _ n hn, submoduleSubfieldIdentity, submoduleSubfieldIdentity, hA', hoff' ω n hn]
  have injectiveWord : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => artinLSeriesEq_19 _ _ _ _ ω hn
    have hA1' : A (β' ω) = A ω := hA0Impl _ _ h1
    have coefficientNormInProof : T (β' ω) = T ω := adicAbvInProof fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : submoduleSize I' (β' ω) = submoduleSize I' ω := funext fun m => h1 m.1 fun hk => hRenaming_2 m.1 hk m.2
    have extInProof : sizeInProof_5 F s hs (β' ω) (A ω) = sizeInProof_5 F s hs ω (A ω) * sumMemSubmodule_2 hg ω := by
      rw [sizeIdentity_21]
      simp only [a₁, add_sub_cancel_left, matrixIdentity_215]
    have h2 : π (β' ω) = linearIndependentIdentity I' (β' ω) ((sizeInProof_5 F s hs ω (A ω) * sumMemSubmodule_2 hg ω) (submoduleSize I' ω)) := by
      show linearIndependentIdentity I' (β' ω) (sizeInProof_5 F s hs (β' ω) (A (β' ω)) (submoduleSize I' (β' ω))) = _
      rw [hA1', extInProof, hx1]
    have h3 : β'.symm (π (β' ω)) = linearIndependentIdentity I' ω ((sizeInProof_5 F s hs ω (A ω) * sumMemSubmodule_2 hg ω) (submoduleSize I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, dependsOnInProof_17 fun i hi => artinLSeriesEq_3 _ _ fun h => Finset.disjoint_left.1 disjointInProof_25 hi h,
          adicAbvInProof fun i hi => artinLSeriesEq_3 _ _ fun h => Finset.disjoint_left.1 disjointInProof_23 hi h]
      funext n
      rw [equivPermIdentity_16, ha]
      by_cases hInfinitePlace_3 : n ∈ I'
      · have hNatDegreeNeCastNeZero : n ∉ K := fun hk => hRenaming_2 n hk hInfinitePlace_3
        rw [equivPermEqOne F s hs hf _ hNatDegreeNeCastNeZero, h2, artinLSeriesEq_2 _ _ hInfinitePlace_3, artinLSeriesEq_2 _ _ hInfinitePlace_3]
        rfl
      · rw [h2, artinLSeriesEq_3 _ _ hInfinitePlace_3, artinLSeriesEq_3 _ _ hInfinitePlace_3, submoduleSubfieldIdentity, Equiv.symm_apply_apply]
    rw [h3, hg.submoduleSizeIdentity_17]
    show linearIndependentIdentity I' (linearIndependentIdentity I' ω _) ((sizeInProof_5 F s hs (linearIndependentIdentity I' ω _) (A (linearIndependentIdentity I' ω _))).symm (submoduleSize I' (linearIndependentIdentity I' ω _))) = _
    rw [sizeInProof_15 F s hs (fun n hn => artinLSeriesEq_3 _ _ fun h => hRenaming_2 n hn h),
      dependsOnInProof_17 fun i hi => artinLSeriesEq_3 _ _ fun h => Finset.disjoint_left.1 disjointInProof_25 hi h, submoduleSizeEqX_2, unfoldEqInProof_17,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨hEqInProof_86, b, ⟨J ∪ K ∪ I', hMem_36, Finset.disjoint_union_right.2 ⟨hDisjointEqDisjointUnionRight_2, disjointInProof_23⟩⟩, ⟨J ∪ K, hMulBound_33, hDisjointEqDisjointUnionRight_2⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (injectiveWord ω).symm

theorem distLeMul_70 {X : Type} [MetricSpace X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]
    {I J I' : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) (disjointInProof_23 : Disjoint I I') (disjointInProof_25 : Disjoint J I')
    {T : MixedSampleSpace → Γ} (hT : (FamElimInrDepNilData.cardLeMul I).Is T) {A : MixedSampleSpace → G} (dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : mixedRenamingGroup} (renamingInProof_10 : Renaming ς.1 (I ∪ J))
    (hLocEqAdd_2 : moveVar ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : RenamingDisjointCondition I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : mixedRenamingGroup} (hg : RenamingKeepKeepData g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', hHSInjectiveIdentity⟩, rfl⟩ := injectiveIdentity_3 hIJ disjointInProof_23 disjointInProof_25 hT dependsOnInProof_17 hι renamingInProof_10 hLocEqAdd_2 hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' hHSInjectiveIdentity
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        distBound_262 π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact distBound_293 ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end ArtinLSeries.FamilyOperations.RenamingPermTheory
