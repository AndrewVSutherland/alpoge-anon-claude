module

public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

@[expose] public section

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.ProdBiUnionBiUnionSubsetTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem disjointEqQ_2 (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset MixedAlphabetIndex),
    ∃ J : Fin n → Finset MixedAlphabetIndex, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (SizeCarrier_2 (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := disjointEqQ I hq
    obtain ⟨J, hJImpl, hd, hc⟩ := disjointEqQ_2 q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset MixedAlphabetIndex) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (hJImpl i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (hJImpl j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (hJImpl i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem cardEqSize (J : Finset MixedAlphabetIndex) : Fintype.card (SizeCarrier_2 J) = ∏ n ∈ J, CoordinateAlphabet.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def submoduleInProof_672 {Γ : Type} [Fintype Γ] (J : Finset MixedAlphabetIndex) (h : Fintype.card (SizeCarrier_2 J) = Fintype.card Γ) :
    MixedSampleSpace → Γ :=
  fun ω => Fintype.equivOfCardEq h (submoduleSize J ω)

theorem submoduleIff_73 {Γ : Type} [Fintype Γ] (J : Finset MixedAlphabetIndex)
    (h : Fintype.card (SizeCarrier_2 J) = Fintype.card Γ) (ω ω' : MixedSampleSpace) :
    submoduleInProof_672 J h ω = submoduleInProof_672 J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold submoduleInProof_672
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem unionIff {Γ Δ : Type} {E : MixedSampleSpace → Γ} {F : MixedSampleSpace → Δ} {J K : Finset MixedAlphabetIndex}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : MixedSampleSpace) : pairVariables E F ω = pairVariables E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [pairVariables, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem univIff_6 {κ Γ : Type} [Fintype κ] {E : κ → MixedSampleSpace → Γ} {J : κ → Finset MixedAlphabetIndex}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : MixedSampleSpace) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem setoidIffSetoid {Γ : Type} {E : MixedSampleSpace → Γ} {J : Finset MixedAlphabetIndex}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (FamElimInrDepNilData.cardLeMul J).Is E := by
  rw [setoidIff]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : MixedSampleSpace) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem dependsOnInProof_11 {Γ : Type} {E : MixedSampleSpace → Γ} {J : Finset MixedAlphabetIndex}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set MixedAlphabetIndex) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end ArtinLSeries.GaloisConjugateShifts.ProdBiUnionBiUnionSubsetTheory

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArtinLSeries.GaloisConjugateShifts.ProdBiUnionBiUnionSubsetTheory

theorem disjointGt_2 {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset MixedAlphabetIndex) :
    ∃ (X : Fin (r + 1) × ν → MixedSampleSpace → Γ) (T : MixedSampleSpace → Θ) (B : Fin (r + 1) → FamElimInrDepNilData) (J : Finset MixedAlphabetIndex),
      Disjoint I J ∧ DependsOn (pairVariables (fun o x => X x o) T) (J : Set MixedAlphabetIndex) ∧
      IsUniformLocal (pairVariables (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (pairVariables T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).LocSetoidCondition fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨SubmoduleInrInlCondition, hIT, hcTImpl⟩ := disjointEqQ I (Fintype.card_pos (α := Θ))
  obtain ⟨SubmoduleExpSymCondition_2, withTopInProof_7, hHcoordEachIdentity, hcF⟩ := disjointEqQ_2 (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ SubmoduleInrInlCondition)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set submoduleSubmoduleZMod : Fin (r + 1) × ν → Finset MixedAlphabetIndex := fun x => SubmoduleExpSymCondition_2 (e x) with hJx
  have hcx : ∀ x, Fintype.card (SizeCarrier_2 (submoduleSubmoduleZMod x)) = Fintype.card Γ := fun x => hcF (e x)
  have hxTImpl : ∀ x, Disjoint SubmoduleInrInlCondition (submoduleSubmoduleZMod x) := fun x => (Finset.disjoint_union_left.1 (withTopInProof_7 (e x))).2
  have hxI : ∀ x, Disjoint I (submoduleSubmoduleZMod x) := fun x => (Finset.disjoint_union_left.1 (withTopInProof_7 (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (submoduleSubmoduleZMod x) (submoduleSubmoduleZMod y) := fun x y h => hHcoordEachIdentity _ _ (e.injective.ne h)
  let T : MixedSampleSpace → Θ := submoduleInProof_672 SubmoduleInrInlCondition hcTImpl
  let X : Fin (r + 1) × ν → MixedSampleSpace → Γ := fun x => submoduleInProof_672 (submoduleSubmoduleZMod x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ SubmoduleInrInlCondition, ω n = ω' n := submoduleIff_73 SubmoduleInrInlCondition hcTImpl
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ submoduleSubmoduleZMod x, ω n = ω' n := fun x => submoduleIff_73 _ _
  have hP := unionIff (univIff_6 hX) hT
  have hAevalEqPow : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint submoduleSubmoduleZMod :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion submoduleSubmoduleZMod) SubmoduleInrInlCondition :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (hxTImpl x).symm
  refine ⟨X, T, fun l => FamElimInrDepNilData.cardLeMul (SubmoduleInrInlCondition ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => submoduleSubmoduleZMod x.1), Finset.univ.biUnion submoduleSubmoduleZMod ∪ SubmoduleInrInlCondition, ?_, dependsOnInProof_11 hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, hIT⟩
  · refine injInjective (setoidIffSetoid hP) ?_
    calc Fintype.card (SizeCarrier_2 (Finset.univ.biUnion submoduleSubmoduleZMod ∪ SubmoduleInrInlCondition))
        = (∏ x, ∏ n ∈ submoduleSubmoduleZMod x, CoordinateAlphabet.size n) * ∏ n ∈ SubmoduleInrInlCondition, CoordinateAlphabet.size n := by
          rw [cardEqSize, Finset.prod_union hdU, Finset.prod_biUnion hAevalEqPow]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← cardEqSize, hcx, hcTImpl]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem submoduleSubmoduleZMod (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact setoidIffSetoid (unionIff hT (univIff_6 fun x => hX x.1))
  · intro l
    refine elimConditionDisjointRight (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => submoduleSubmoduleZMod x.1) ?_ (dependsOnInProof_11 (univIff_6 fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => hxTImpl y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end ArtinLSeries.GaloisConjugateShifts
