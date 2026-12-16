import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.UnlikelyIntersections.Std
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.IsBasisEncardEqTwoTheory

open JInvariantUnlikelyIntersections (DiscriminantCondition IsCMImpl AlgebraicNumbersImpl)

noncomputable section

abbrev isAlgebraicInProof_8 (K0 : IntermediateField ℚ ℂ) : Algebra K0 (DualNumberInProof ℂ) :=
  (dualNumber_6.comp (algebraMap K0 ℂ)).toAlgebra

theorem dualNumberIdentity_9 (K0 : IntermediateField ℚ ℂ) (s : Set (DualNumberInProof ℂ)) :
    letIDualNumber K0 s = @UnlikelyIntersections.setTrdeg K0 (DualNumberInProof ℂ) _ _ (isAlgebraicInProof_8 K0) s := rfl

theorem mvPolynomialAeval_55 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (DualNumberInProof ℂ) (Fin n) _ _ (isAlgebraicInProof_8 K0) (dualNumber_8 x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : DualNumberInProof ℂ) := by
  letI : Algebra K0 (DualNumberInProof ℂ) := isAlgebraicInProof_8 K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem dualNumberIff (f : ℕ → ℂ) : ((f : DualNumberInProof ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem rangeIdentity_187 (matroidInProof_5 : UnlikelyIntersections.S.MvPolynomialAevalCondition_26) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : mvPolynomialInProof_339 K0 x = mvPolynomialInProof_339 K0 y) :
    letIDualNumber K0 (Set.range (dualNumber_8 x)) = letIDualNumber K0 (Set.range (dualNumber_8 y)) := by
  rw [dualNumberIdentity_9, dualNumberIdentity_9]
  letI : Algebra K0 (DualNumberInProof ℂ) := isAlgebraicInProof_8 K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (dualNumber_8 x) p = 0 ↔ MvPolynomial.aeval (dualNumber_8 y) p = 0 := by
    intro p
    rw [mvPolynomialAeval_55, mvPolynomialAeval_55, dualNumberIff, dualNumberIff]
    exact Set.ext_iff.1 h p
  have := matroidInProof_5 K0 (DualNumberInProof ℂ) (DualNumberInProof ℂ) (Fin n) (dualNumber_8 x) (dualNumber_8 y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem constEqC {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem countableIntermediateField_2 {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem encardBound_15 {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (hbasisInr : B ⊆ Set.range (algebraMap C' F)) :
    UnlikelyIntersections.setTrdeg C' A + B.encard ≤ UnlikelyIntersections.setTrdeg C A := by
  obtain ⟨J, hJImpl⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hJImpl.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact hbasisInr) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ hBBound_8
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, hBBound_8⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset hJImpl.subset hBA)
  rw [Set.encard_union_eq hdisj, hJImpl.encard_eq_eRk] at h1
  exact h1

theorem isAlgebraicInProof_100 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : UnlikelyIntersections.setTrdeg C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem injectiveToRingHomLe_2 (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    UnlikelyIntersections.setTrdeg K0 (σ '' s) ≤ UnlikelyIntersections.setTrdeg K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, hJImpl⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have hInlIdentity_15 : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := hJImpl.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp hJImpl.indep
  rw [← hInlIdentity_15] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← hJImpl.encard_eq_eRk, ← hInlIdentity_15, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem algebraicIndependentGt_17 {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem rangeEqEncard {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    UnlikelyIntersections.setTrdeg K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem zModIdentity_3 (coefficientNormInProof_18 : IntermediateFieldAlgebraicCondition_3) (matroidInProof_12 : IntermediateFieldCountableCondition_3) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have hCoeffDistinct : c = a := Subtype.ext hca
    rw [← hCoeffDistinct]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := countableIntermediateField_2 (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := coefficientNormInProof_18 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := matroidInProof_12 K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem submoduleMatrix_31 (matroidInProof_5 : UnlikelyIntersections.S.MvPolynomialAevalCondition_26) (coefficientNormMvPolynomial_3 : IntermediateFieldCountableCondition_2) (coefficientNormInProof_18 : IntermediateFieldAlgebraicCondition_3) (matroidInProof_12 : IntermediateFieldCountableCondition_3) (matroidInProof_7 : IntermediateFieldRangeCondition_2) : submoduleMatrix_9 := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have hIsCompactEqBy : Countable K0 := by
    rw [← hS]
    exact countableIntermediateField_2 _ S.countable_toSet
  have hbas : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas hbas using hbas
  obtain ⟨I, hI⟩ := constEqC bas
  obtain ⟨tt, httImpl⟩ := coefficientNormMvPolynomial_3 K0 hIsCompactEqBy (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := httImpl.comp e e.injective
  have homogeneousComponentMemMove : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := hbas m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := zModIdentity_3 coefficientNormInProof_18 matroidInProof_12 K0 (x m) I (algebraicIndependentGt_17 hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using homogeneousComponentMemMove
  obtain ⟨hC', hidImpl⟩ := matroidInProof_7 n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let intermediateFieldAdjoin_57 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ intermediateFieldAdjoin_57 := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have hIsMaxOrderIndexSetEqHbest : intermediateFieldAdjoin_57.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [intermediateFieldAdjoin_57, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 intermediateFieldAdjoin_57 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 intermediateFieldAdjoin_57 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htmemImpl : ∀ i : I, t i ∈ intermediateFieldAdjoin_57 := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have htKImpl : Set.range t ⊆ Set.range (algebraMap intermediateFieldAdjoin_57 ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, htmemImpl i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have fEqZero_4 : Function.Injective t := ht.injective
  have hRangeEqEncard : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, fEqZero_4.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic intermediateFieldAdjoin_57 (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply isAlgebraicInProof_100 (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := encardBound_15 (C := K0) (C' := intermediateFieldAdjoin_57) (Set.range (x' m)) (Set.range t) hBt hsub htKImpl
    have hb := hbas m
    rw [hm] at hb
    have h2 : UnlikelyIntersections.setTrdeg K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← rangeEqEncard hb]
      exact injectiveToRingHomLe_2 K0 (σ m) _
    rw [hRangeEqEncard] at h1
    have h3 := h1.trans h2
    generalize UnlikelyIntersections.setTrdeg intermediateFieldAdjoin_57 (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have hCalg : RangeCondition_4 intermediateFieldAdjoin_57 x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have hmainImpl := hAlg intermediateFieldAdjoin_57 hIsMaxOrderIndexSetEqHbest x' r hCalg halg
  have hrk := rangeIdentity_187 matroidInProof_5 K0 x' x hidImpl
  rw [← hrk]
  rw [dualNumberIdentity_9] at hmainImpl ⊢
  letI iK : Algebra K0 (DualNumberInProof ℂ) := isAlgebraicInProof_8 K0
  letI iK' : Algebra intermediateFieldAdjoin_57 (DualNumberInProof ℂ) := isAlgebraicInProof_8 intermediateFieldAdjoin_57
  have hPointSubmoduleBound := @IsScalarTower.of_algebraMap_eq K0 intermediateFieldAdjoin_57 (DualNumberInProof ℂ) _ _ _ _ (isAlgebraicInProof_8 intermediateFieldAdjoin_57) (isAlgebraicInProof_8 K0)
    (fun _ => rfl)
  let toXInProof : ℂ →ₐ[K0] DualNumberInProof ℂ := { dualNumber_6 with commutes' := fun _ => rfl }
  have hInjectiveEqToRingHom_5 : Function.Injective toXInProof := toXInProof.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (toXInProof ∘ t) → DualNumberInProof ℂ) :=
    (ht.map' hInjectiveEqToRingHom_5).to_subtype_range
  have hBA : Set.range (toXInProof ∘ t) ⊆ Set.range (dualNumber_8 x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : DualNumberInProof ℂ) = (((fun _ => t i) : ℕ → ℂ) : DualNumberInProof ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have hbasisInr : Set.range (toXInProof ∘ t) ⊆ Set.range (algebraMap intermediateFieldAdjoin_57 (DualNumberInProof ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, htmemImpl i⟩, rfl⟩
  have hstar := @encardBound_15 K0 intermediateFieldAdjoin_57 (DualNumberInProof ℂ) _ _ _ _ (isAlgebraicInProof_8 intermediateFieldAdjoin_57) (isAlgebraicInProof_8 K0) hPointSubmoduleBound
    (Set.range (dualNumber_8 x')) _ hBs hBA hbasisInr
  have hRangeEqEncard_2 : (Set.range (toXInProof ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (hInjectiveEqToRingHom_5.comp fEqZero_4).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [hRangeEqEncard_2] at hstar
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, hm2Impl⟩ := (hI.and hC.1).exists
    have hb := hbas m
    rw [hm1] at hb
    rw [← rangeEqEncard hb]
    exact hm2Impl.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + UnlikelyIntersections.setTrdeg intermediateFieldAdjoin_57 (Set.range (dualNumber_8 x'))) + I.encard :=
        add_le_add hmainImpl hw
    _ = r + (UnlikelyIntersections.setTrdeg intermediateFieldAdjoin_57 (Set.range (dualNumber_8 x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + UnlikelyIntersections.setTrdeg K0 (Set.range (dualNumber_8 x')) := add_le_add le_rfl hstar

open Filter Topology

def mvPolynomialInProof_206 (s : IooCarrier) : subringInProof_2 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : IooCarrier => ℂ) s).comp subringInProof_2.val

theorem mvPolynomialInProof_863 (s : IooCarrier) (f : subringInProof_2) : mvPolynomialInProof_206 s f = (f : IooCarrier → ℂ) s := rfl

theorem valueEqZero_1248 (f : subringInProof_2) : f = 0 ↔ ∀ s, (f : IooCarrier → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem mvPolynomialAeval_72 {σ : Type} (f : σ → subringInProof_2) (H : MvPolynomial σ ℂ) (s : IooCarrier) :
    (MvPolynomial.aeval f H : IooCarrier → ℂ) s = MvPolynomial.eval (fun j => (f j : IooCarrier → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (mvPolynomialInProof_206 s) H
  rw [mvPolynomialInProof_863] at h
  rw [h]
  rfl

theorem mvPolynomialEqAlgebraMap_27 [IsDomain subringInProof_2] {σ : Type} (f : σ → subringInProof_2) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap subringInProof_2 (FractionRing subringInProof_2) (f j)) H =
      algebraMap subringInProof_2 (FractionRing subringInProof_2) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ subringInProof_2 (FractionRing subringInProof_2)) H).symm

theorem valueEqZero_903 [IsDomain subringInProof_2] {σ : Type} (f : σ → subringInProof_2) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap subringInProof_2 (FractionRing subringInProof_2) (f j)) H = 0 ↔
      ∀ s : IooCarrier, MvPolynomial.eval (fun j => (f j : IooCarrier → ℂ) s) H = 0 := by
  rw [mvPolynomialEqAlgebraMap_27, map_eq_zero_iff _ (IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)), valueEqZero_1248]
  simp only [mvPolynomialAeval_72]

theorem fIdentity_41 {β : Type} (u v : β) (f : Fin 2 → β) (rEqZero : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact rEqZero
  · exact hf1

theorem valueEqZero_948 [IsDomain subringInProof_2] (f1 f2 : subringInProof_2) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap subringInProof_2 (FractionRing subringInProof_2) f1, algebraMap subringInProof_2 (FractionRing subringInProof_2) f2] H = 0 ↔
      ∀ s : IooCarrier, MvPolynomial.eval ![(f1 : IooCarrier → ℂ) s, (f2 : IooCarrier → ℂ) s] H = 0 := by
  have h := valueEqZero_903 ![f1, f2] H
  have e1 : (fun j => algebraMap subringInProof_2 (FractionRing subringInProof_2) (![f1, f2] j)) =
      ![algebraMap subringInProof_2 (FractionRing subringInProof_2) f1, algebraMap subringInProof_2 (FractionRing subringInProof_2) f2] :=
    fIdentity_41 _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : subringInProof_2) : IooCarrier → ℂ) s) = ![(f1 : IooCarrier → ℂ) s, (f2 : IooCarrier → ℂ) s] :=
    fIdentity_41 _ _ _ rfl rfl
  rw [e2]

theorem analyticOnNhdIooMem (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : IooCarrier => f s) ∈ subringInProof_2 := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : IooCarrier, (fun s : IooCarrier => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem unfoldDifPosEq_4 {w : ℂ} (hw : 0 < w.im) : UnlikelyIntersections.upperHalfPlaneOfComplex w = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex w := by
  unfold UnlikelyIntersections.upperHalfPlaneOfComplex JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem unfoldDifPosEq_3 {w : ℂ} (hw : 0 < w.im) : UnlikelyIntersections.upperHalfPlaneOfComplex w = JInvariantUnlikelyIntersections.discriminantInProof ⟨w, hw⟩ := by
  unfold UnlikelyIntersections.upperHalfPlaneOfComplex
  rw [dif_pos hw]

theorem discriminantInProof_5 {w : ℂ} (hw : 0 < w.im) : DiscriminantCondition 1 (UnlikelyIntersections.upperHalfPlaneOfComplex w) (UnlikelyIntersections.upperHalfPlaneOfComplex w) := by
  rw [unfoldDifPosEq_3 hw]
  exact JInvariantUnlikelyIntersections.discriminantInProof_4 _

theorem analyticAtInProof_34 (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ UnlikelyIntersections.upperHalfPlaneOfComplex w := by
  have hopen : IsOpen JInvariantUnlikelyIntersections.HsInProof := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : JInvariantUnlikelyIntersections.HsInProof ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (unfoldDifPosEq_4 hu).symm

theorem analyticAtGt_58 (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (f s)) t :=
  ((analyticAtInProof_34 hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem continuousOnGtIcc_2 (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (himImpl : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => UnlikelyIntersections.upperHalfPlaneOfComplex (f t)) (Set.Icc 0 1) :=
  fun t ht => ((analyticAtInProof_34 hJ1 (himImpl t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem icc_15 {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem continuousGtEvalEval (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem icc_23 (matroidInProof_3 : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DiscriminantCondition N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (JInvariantUnlikelyIntersections.notImPosUpperHalfPlane _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := matroidInProof_3 N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (continuousGtEvalEval Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := icc_15 hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem icc_18 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : IooCarrier, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : IooCarrier := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := icc_15 hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem algebraicIndependentIffIsAlgebraic_2 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem uMemAlgebraicIndependent {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [algebraicIndependentIffIsAlgebraic_2]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem uMemAlgebraicIndependent_2 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have hA0Impl : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff hA0Impl).2 (by rw [mul_comm]; exact h)
  apply uMemAlgebraicIndependent
  rw [hu]
  exact div_mem hB hA

theorem uMemAlgebraicIndependent_3 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (hc2Impl : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [algebraicIndependentIffIsAlgebraic_2]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact hc2Impl (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem algebraicIndependentMatroidIndep {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have hvImpl := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hvImpl huv
    · exact absurd hvImpl.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := fIdentity_41 _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem oneBound_436 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    UnlikelyIntersections.setTrdeg C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ UnlikelyIntersections.setTrdeg C S := by
    have h1 : (1 : ℕ∞) < UnlikelyIntersections.setTrdeg C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, hH0⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact algebraicIndependentMatroidIndep huv hI H hH hH0

theorem hNeMvPolynomial_2 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : UnlikelyIntersections.setTrdeg C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra hNeInProof
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact hNeInProof ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem mvPolynomialDistinct_26 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have hidImpl : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [hidImpl, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply fIdentity_41 <;> simp
    rw [hf]
    exact h

theorem ncardEqAlgebraMap (matroidInProof_14 : SubringIooCarrierCondition) (mvPolynomialInProof : IntermediateField ℚ ℂ) [Countable mvPolynomialInProof] {n : ℕ}
    (SubalgebraIsDomainCondition : Fin n → subringInProof_2) :
    ∃ s0 : IooCarrier, ∀ p : MvPolynomial (Fin n) mvPolynomialInProof,
      MvPolynomial.aeval (fun i => (SubalgebraIsDomainCondition i : IooCarrier → ℂ) s0) p = 0 →
        ∀ s : IooCarrier, MvPolynomial.aeval (fun i => (SubalgebraIsDomainCondition i : IooCarrier → ℂ) s) p = 0 := by
  let fpImpl : MvPolynomial (Fin n) mvPolynomialInProof → subringInProof_2 := fun p =>
    MvPolynomial.aeval SubalgebraIsDomainCondition (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) p)
  have hfp : ∀ p s, (fpImpl p : IooCarrier → ℂ) s = MvPolynomial.aeval (fun i => (SubalgebraIsDomainCondition i : IooCarrier → ℂ) s) p := by
    intro p s
    simp only [fpImpl]
    rw [mvPolynomialAeval_72, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) mvPolynomialInProof) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let notInPrime : Set IooCarrier := ⋃ p ∈ {p : MvPolynomial (Fin n) mvPolynomialInProof | fpImpl p ≠ 0},
    {s | (fpImpl p : IooCarrier → ℂ) s = 0}
  have hBad : notInPrime.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      matroidInProof_14 (fpImpl p : IooCarrier → ℂ) (fpImpl p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set IooCarrier).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk IooCarrier ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : IooCarrier, s0 ∉ notInPrime := by
    by_contra hc
    push_neg at hc
    exact hunc (hBad.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra hNeInProof
  have hp0 : fpImpl p ≠ 0 := by
    intro h
    apply hNeInProof
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (fpImpl p : IooCarrier → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem mvPolynomialIdentity_525 [IsDomain subringInProof_2] (mvPolynomialInProof : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing subringInProof_2) (p : MvPolynomial (Fin n) mvPolynomialInProof) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem countableInl (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (inlInProof : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (intermediateFieldInProof_57 K0 inlInProof J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := countableIntermediateField_2 (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact countableIntermediateField_2 (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image inlInProof).countable)

theorem isAlgebraicIntermediateField_11 (mvPolynomialInProof : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ mvPolynomialInProof) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin AlgebraicNumbersImpl ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin AlgebraicNumbersImpl ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin mvPolynomialInProof ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) mvPolynomialInProof ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((mvPolynomialInProof : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v hvImpl
      rcases hvImpl with hvImpl | hvImpl
      · left
        exact hQb hvImpl
      · right
        exact hvImpl
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin AlgebraicNumbersImpl ({x} : Set ℂ) →+* IntermediateField.adjoin mvPolynomialInProof ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin AlgebraicNumbersImpl ({x} : Set ℂ))
      (IntermediateField.adjoin mvPolynomialInProof ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin AlgebraicNumbersImpl ({x} : Set ℂ))
      (IntermediateField.adjoin mvPolynomialInProof ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin mvPolynomialInProof ({x} : Set ℂ))

theorem algebraMapIdentity_36 [IsDomain subringInProof_2] (D : Derivation ℂ (FractionRing subringInProof_2) (FractionRing subringInProof_2))
    (hD : ∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = vandermondeGtDet f ∧
      D (algebraMap subringInProof_2 (FractionRing subringInProof_2) f) = algebraMap subringInProof_2 (FractionRing subringInProof_2) g)
    (f u w : subringInProof_2) (h : ∀ s, vandermondeGtDet f s = vandermondeGtDet u s * (w : IooCarrier → ℂ) s) :
    D (algebraMap subringInProof_2 (FractionRing subringInProof_2) f) =
      D (algebraMap subringInProof_2 (FractionRing subringInProof_2) u) * algebraMap subringInProof_2 (FractionRing subringInProof_2) w := by
  obtain ⟨subInProof_11, hgf, hDf⟩ := hD f
  obtain ⟨isUnitDet_2, hgu, hValuationEqOne⟩ := hD u
  have hg : subInProof_11 = isUnitDet_2 * w := by
    apply Subtype.ext
    funext s
    show (subInProof_11 : IooCarrier → ℂ) s = (isUnitDet_2 : IooCarrier → ℂ) s * (w : IooCarrier → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, hValuationEqOne, hg, map_mul]

theorem algebraMapIdentity_512 [IsDomain subringInProof_2] (Q R X : subringInProof_2) (hQR : ∀ s, (Q : IooCarrier → ℂ) s ^ 3 ≠ (R : IooCarrier → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : IooCarrier → ℂ) s ^ 3 / ((Q : IooCarrier → ℂ) s ^ 3 - (R : IooCarrier → ℂ) s ^ 2) =
      (X : IooCarrier → ℂ) s) (s0 : IooCarrier) :
    1728 * algebraMap subringInProof_2 (FractionRing subringInProof_2) Q ^ 3 /
        (algebraMap subringInProof_2 (FractionRing subringInProof_2) Q ^ 3 - algebraMap subringInProof_2 (FractionRing subringInProof_2) R ^ 2) =
      algebraMap subringInProof_2 (FractionRing subringInProof_2) X := by
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  have hden : algebraMap subringInProof_2 (FractionRing subringInProof_2) Q ^ 3 - algebraMap subringInProof_2 (FractionRing subringInProof_2) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := hInjectiveEqSubtype_5 (by rw [h0, map_zero])
    have h2 := congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : subringInProof_2) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : IooCarrier → ℂ) s ^ 3 - (R : IooCarrier → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap subringInProof_2 (FractionRing subringInProof_2)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem idealDistinct {n : ℕ} (U : Finset (Fin n)) (subalgebraInProof_9 : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, subalgebraInProof_9 i k → subalgebraInProof_9 k i) (hrefl : ∀ i, subalgebraInProof_9 i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ subalgebraInProof_9 i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, subalgebraInProof_9 i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ subalgebraInProof_9 i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, hExistsMaxImageCard_2, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hExistsMaxImageCard_2
  refine ⟨T1, hExistsMaxImageCard_2.1, hExistsMaxImageCard_2.2, fun i hi => ?_⟩
  by_cases hiTImpl : i ∈ T1
  · exact ⟨i, hiTImpl, hrefl i⟩
  by_contra hno
  push_neg at hno
  have hinsImpl : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi hExistsMaxImageCard_2.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact hExistsMaxImageCard_2.2 x hx y hy hxy
  have h1 := hmax _ hinsImpl
  rw [Finset.card_insert_of_notMem hiTImpl] at h1
  omega


section gen
variable [IsDomain subringInProof_2] [FaithfulSMul ℂ (FractionRing subringInProof_2)]

theorem algebraMapMemAlgebraicIndependent_2 (S : Set (FractionRing subringInProof_2)) (p q r s w v : subringInProof_2) (s0 : IooCarrier)
    (hp : algebraMap subringInProof_2 (FractionRing subringInProof_2) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap subringInProof_2 (FractionRing subringInProof_2) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap subringInProof_2 (FractionRing subringInProof_2) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap subringInProof_2 (FractionRing subringInProof_2) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap subringInProof_2 (FractionRing subringInProof_2) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (hdetImpl : (p : IooCarrier → ℂ) s0 * (s : IooCarrier → ℂ) s0 - (q : IooCarrier → ℂ) s0 * (r : IooCarrier → ℂ) s0 ≠ 0) :
    algebraMap subringInProof_2 (FractionRing subringInProof_2) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)).closure S := by
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  have hA : algebraMap subringInProof_2 (FractionRing subringInProof_2) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap subringInProof_2 (FractionRing subringInProof_2) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine uMemAlgebraicIndependent_2 S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨hA0Impl, hB0⟩ := hc
    have hA1 : (r : IooCarrier → ℂ) s0 * (w : IooCarrier → ℂ) s0 + (s : IooCarrier → ℂ) s0 = 0 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) (hInjectiveEqSubtype_5 (hA0Impl.trans (map_zero _).symm))
    have hB1 : (p : IooCarrier → ℂ) s0 * (w : IooCarrier → ℂ) s0 + (q : IooCarrier → ℂ) s0 = 0 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) (hInjectiveEqSubtype_5 (hB0.trans (map_zero _).symm))
    apply hdetImpl
    linear_combination ((p : IooCarrier → ℂ) s0) * hA1 - ((r : IooCarrier → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap subringInProof_2 (FractionRing subringInProof_2)) (by rw [hm]; exact mul_comm _ _)

theorem algebraMapMemAlgebraicIndependent (S : Set (FractionRing subringInProof_2)) (p q r s v : subringInProof_2) (s0 : IooCarrier)
    (hp : algebraMap subringInProof_2 (FractionRing subringInProof_2) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap subringInProof_2 (FractionRing subringInProof_2) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap subringInProof_2 (FractionRing subringInProof_2) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap subringInProof_2 (FractionRing subringInProof_2) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : IooCarrier → ℂ) s0 ≠ 0) :
    algebraMap subringInProof_2 (FractionRing subringInProof_2) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)).closure S := by
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  refine uMemAlgebraicIndependent_3 S _ (algebraMap subringInProof_2 (FractionRing subringInProof_2) r)
    (algebraMap subringInProof_2 (FractionRing subringInProof_2) s - algebraMap subringInProof_2 (FractionRing subringInProof_2) p)
    (- algebraMap subringInProof_2 (FractionRing subringInProof_2) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) (hInjectiveEqSubtype_5 (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap subringInProof_2 (FractionRing subringInProof_2)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing subringInProof_2) * h2

theorem algebraMapMemAlgebraicIndependent_3 (S : Set (FractionRing subringInProof_2)) (p q r s w : subringInProof_2) (c : ℂ) (s0 : IooCarrier)
    (hp : algebraMap subringInProof_2 (FractionRing subringInProof_2) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap subringInProof_2 (FractionRing subringInProof_2) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap subringInProof_2 (FractionRing subringInProof_2) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap subringInProof_2 (FractionRing subringInProof_2) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ subringInProof_2 c * (r * w + s))
    (hdetImpl : (p : IooCarrier → ℂ) s0 * (s : IooCarrier → ℂ) s0 - (q : IooCarrier → ℂ) s0 * (r : IooCarrier → ℂ) s0 ≠ 0) :
    algebraMap subringInProof_2 (FractionRing subringInProof_2) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)).closure S := by
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  have hc : algebraMap subringInProof_2 (FractionRing subringInProof_2) (algebraMap ℂ subringInProof_2 c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap subringInProof_2 (FractionRing subringInProof_2) (p - algebraMap ℂ subringInProof_2 c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap subringInProof_2 (FractionRing subringInProof_2) (algebraMap ℂ subringInProof_2 c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine uMemAlgebraicIndependent_2 S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hA0Impl, hB0⟩ := hcon
    have hA1 : (p : IooCarrier → ℂ) s0 - c * (r : IooCarrier → ℂ) s0 = 0 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) (hInjectiveEqSubtype_5 (hA0Impl.trans (map_zero _).symm))
    have hB1 : c * (s : IooCarrier → ℂ) s0 - (q : IooCarrier → ℂ) s0 = 0 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) (hInjectiveEqSubtype_5 (hB0.trans (map_zero _).symm))
    apply hdetImpl
    linear_combination ((s : IooCarrier → ℂ) s0) * hA1 + ((r : IooCarrier → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap subringInProof_2 (FractionRing subringInProof_2)) (by linear_combination hm)

end gen

theorem cardBound_240 [IsDomain subringInProof_2] [FaithfulSMul ℂ (FractionRing subringInProof_2)] {n : ℕ} (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n)
    (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (inlInProof : Fin n → ℂ) (depInProof_133 : DepTauCardDepData T subgroupEquiv_3 a inlInProof) (subgroupSubgroupEquiv_5 : PowerSeriesCoeffCondition subgroupInProof_8 a subgroupEquiv_3 g z)
    (J : Finset (Fin n)) (hJImpl : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → subringInProof_2) (hZImpl : ∀ i s, (Z i : IooCarrier → ℂ) s = z s i) :
    ∃ S : Set (FractionRing subringInProof_2),
      UnlikelyIntersections.setTrdeg ℂ S ≤ 1 + ((T.card - ((J \ subgroupEquiv_3).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)).closure S := by
  classical
  obtain ⟨hgA, -, -, hptImpl, hH⟩ := subgroupSubgroupEquiv_5
  obtain ⟨-, hMatroid_5, -, hoff⟩ := depInProof_133
  have hIoo : ∀ s : IooCarrier, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : IooCarrier := ⟨1 / 2, by norm_num, by norm_num⟩
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)
  let subalgebraInProof_8 : Fin n → Fin 2 → Fin 2 → subringInProof_2 := fun i r s =>
    ⟨fun u => g u i r s, analyticOnNhdIooMem _ (hgA i r s).2⟩
  let fractionRing_13 : Set (FractionRing subringInProof_2) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (subalgebraInProof_8 q.1 q.2.1 q.2.2))
  let X := (J \ subgroupEquiv_3).image a
  let ZsImpl : Set (FractionRing subringInProof_2) := (fun k => algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z k)) '' ↑(T \ X)
  have hNormLeT : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have hMvPolynomialIdentity_27 : ∀ S : Set (FractionRing subringInProof_2), fractionRing_13 ⊆ S → ∀ i r s,
      algebraMap subringInProof_2 (FractionRing subringInProof_2) (subalgebraInProof_8 i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have hHasStrictDerivAtSmulIdentity : ∀ i, subalgebraInProof_8 i 0 0 * Z (a i) + subalgebraInProof_8 i 0 1 = Z i * (subalgebraInProof_8 i 1 0 * Z (a i) + subalgebraInProof_8 i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : IooCarrier → ℂ) s + g s i 0 1 =
      (Z i : IooCarrier → ℂ) s * (g s i 1 0 * (Z (a i) : IooCarrier → ℂ) s + g s i 1 1)
    rw [hZImpl, hZImpl]
    exact ((hptImpl s (hIoo s)).2 i).2.2.1
  have hdetImpl : ∀ i (s : IooCarrier), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((hptImpl s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (subalgebraInProof_8 i 0 0 : IooCarrier → ℂ) s0 * (subalgebraInProof_8 i 1 1 : IooCarrier → ℂ) s0 -
      (subalgebraInProof_8 i 0 1 : IooCarrier → ℂ) s0 * (subalgebraInProof_8 i 1 0 : IooCarrier → ℂ) s0 ≠ 0 := fun i => hdetImpl i s0
  have hlinImpl : ∀ i, ∀ S : Set (FractionRing subringInProof_2), fractionRing_13 ⊆ S →
      algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z (a i)) ∈ S →
        algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z i) ∈ M.closure S := fun i S hBallMembership_3 hZS =>
    algebraMapMemAlgebraicIndependent_2 S _ _ _ _ _ _ s0 (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _)
      (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (hHasStrictDerivAtSmulIdentity i) (hdet' i)
  have hcmImpl : ∀ i ∈ subgroupEquiv_3, ∀ S : Set (FractionRing subringInProof_2), fractionRing_13 ⊆ S →
      algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z i) ∈ M.closure S := by
    intro i hi S hBallMembership_3
    have hm := hHasStrictDerivAtSmulIdentity i
    rw [hMatroid_5 i hi] at hm
    exact algebraMapMemAlgebraicIndependent S _ _ _ _ _ s0 (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _)
      (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) hm (((hptImpl s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ subgroupEquiv_3 → ∀ S : Set (FractionRing subringInProof_2), fractionRing_13 ⊆ S →
      algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S hBallMembership_3
    have hconst : Z j = algebraMap ℂ subringInProof_2 (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : IooCarrier → ℂ) s = z 0 j
      rw [hZImpl]
      exact (hJImpl j).1 hj s (hIoo s)
    have hm := hHasStrictDerivAtSmulIdentity j
    rw [hconst] at hm
    exact algebraMapMemAlgebraicIndependent_3 S _ _ _ _ _ _ s0 (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _)
      (hMvPolynomialIdentity_27 S hBallMembership_3 _ _ _) hm (hdet' j)
  have hZcl : ∀ i, algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z i) ∈ M.closure (fractionRing_13 ∪ ZsImpl) := by
    intro i
    by_cases hi : i ∈ subgroupEquiv_3
    · exact hcmImpl i hi _ Set.subset_union_left
    · obtain ⟨haTImpl, -, -⟩ := hoff i hi
      have hAlgebraMapEqBy : algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z (a i)) ∈ M.closure (fractionRing_13 ∪ ZsImpl) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, hjaImpl⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← hjaImpl]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨haTImpl, hX⟩), rfl⟩)
      have h1 := hlinImpl i (fractionRing_13 ∪ {algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 hAlgebraMapEqBy)) h1
  have hG1Impl : UnlikelyIntersections.setTrdeg ℂ fractionRing_13 ≤ 1 := by
    apply oneBound_436
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, hH0, hHe⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, hH0, (valueEqZero_948 _ _ H).2 (fun s => hHe s (hIoo s))⟩
  have hZs : UnlikelyIntersections.setTrdeg ℂ ZsImpl ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard ZsImpl).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset hNormLeT]
  refine ⟨fractionRing_13 ∪ ZsImpl, ?_, hZcl⟩
  calc UnlikelyIntersections.setTrdeg ℂ (fractionRing_13 ∪ ZsImpl) ≤ UnlikelyIntersections.setTrdeg ℂ fractionRing_13 + UnlikelyIntersections.setTrdeg ℂ ZsImpl := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add hG1Impl hZs

theorem cardBound_282 [IsDomain subringInProof_2] [FaithfulSMul ℂ (FractionRing subringInProof_2)] (matroidInProof_4 : UnlikelyIntersections.RamanujanTrdegSum) (matroidInProof_6 : IsDomainSubringCondition)
    (matroidInProof_2 : MatrixMvPolynomialCondition_3) (coefficientNormInProof : LieCastCondition) (matroidInProof_3 : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition) (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) {n : ℕ} (T subgroupEquiv_3 : Finset (Fin n))
    (a : Fin n → Fin n) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (inlInProof : Fin n → ℂ)
    (depInProof_133 : DepTauCardDepData T subgroupEquiv_3 a inlInProof) (subgroupSubgroupEquiv_5 : PowerSeriesCoeffCondition subgroupInProof_8 a subgroupEquiv_3 g z) (J : Finset (Fin n))
    (hJImpl : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (disjointInProof_24 : Disjoint T1 J) (matroidInProof_10 : T1.Nonempty)
    (hAevalEqPow : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)) (UnlikelyIntersections.upperHalfPlaneOfComplex (z t k)))
    (Z SubalgebraIsDomainCondition : Fin n → subringInProof_2) (hZImpl : ∀ i s, (Z i : IooCarrier → ℂ) s = z s i)
    (iooCarrier_6 : ∀ i s, (SubalgebraIsDomainCondition i : IooCarrier → ℂ) s = UnlikelyIntersections.upperHalfPlaneOfComplex (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ subgroupEquiv_3).image a).card : ℕ) : ℕ∞) +
      UnlikelyIntersections.setTrdeg ℂ ((fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) '' ↑T1) := by
  classical
  have hMatroid := subgroupSubgroupEquiv_5
  obtain ⟨-, hzAImpl, -, hptImpl, -⟩ := subgroupSubgroupEquiv_5
  have himImpl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((hptImpl t ht).2 i).1
  have hIoo : ∀ s : IooCarrier, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : IooCarrier := ⟨1 / 2, by norm_num, by norm_num⟩
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)
  have hz : ∀ i (s : IooCarrier), 0 < ((Z i : IooCarrier → ℂ) s).im := fun i s => by
    rw [hZImpl]
    exact himImpl s (hIoo s) i
  have hByIdentity_510 : ∀ i, i ∉ J → ∃ s s' : IooCarrier, (Z i : IooCarrier → ℂ) s ≠ (Z i : IooCarrier → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [hJImpl]
    exact icc_18 (hzAImpl i).1 (fun s s' => by
      show z s i = z s' i
      rw [← hZImpl, ← hZImpl]
      exact hc s s')
  have hIooCarrier_3 := fun i => matroidInProof_2 (Z i : IooCarrier → ℂ) (Z i).2 (hz i)
  let tA : Fin n → subringInProof_2 := fun i => ⟨_, (hIooCarrier_3 i).1⟩
  let InrGtCondition : Fin n → subringInProof_2 := fun i => ⟨_, (hIooCarrier_3 i).2.1⟩
  let FixMemMvPolynomialSymplecticGroup : Fin n → subringInProof_2 := fun i => ⟨_, (hIooCarrier_3 i).2.2.1⟩
  let StarCastGtCondition : Fin n → subringInProof_2 := fun i => ⟨_, (hIooCarrier_3 i).2.2.2.1⟩
  have heqs : ∀ i (s : IooCarrier),
      vandermondeGtDet (InrGtCondition i) s = vandermondeGtDet (tA i) s * ((InrGtCondition i : IooCarrier → ℂ) s ^ 2 - (FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s) ∧
      vandermondeGtDet (FixMemMvPolynomialSymplecticGroup i) s = vandermondeGtDet (tA i) s * (4 * ((InrGtCondition i : IooCarrier → ℂ) s * (FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s -
        (StarCastGtCondition i : IooCarrier → ℂ) s)) ∧
      vandermondeGtDet (StarCastGtCondition i) s = vandermondeGtDet (tA i) s * (6 * ((InrGtCondition i : IooCarrier → ℂ) s * (StarCastGtCondition i : IooCarrier → ℂ) s -
        (FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s ^ 2)) ∧
      (FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s ^ 3 ≠ (StarCastGtCondition i : IooCarrier → ℂ) s ^ 2 ∧
      1728 * (FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s ^ 3 / ((FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s ^ 3 - (StarCastGtCondition i : IooCarrier → ℂ) s ^ 2) =
        (SubalgebraIsDomainCondition i : IooCarrier → ℂ) s := by
    intro i s
    have h := (hIooCarrier_3 i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, e3Impl, e4, e5⟩ := h
    refine ⟨e1, e2, e3Impl, e4, ?_⟩
    rw [iooCarrier_6, ← hZImpl]
    exact e5
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with matroidInProof_15
  have hc0 : c0 ≠ 0 := by
    rw [matroidInProof_15]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, tA j = algebraMap ℂ subringInProof_2 c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : IooCarrier → ℂ) s / 12 = c0 * (Z j : IooCarrier → ℂ) s
    rw [matroidInProof_15]
    ring
  have httImpl : ∀ j, algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA j) =
      algebraMap ℂ (FractionRing subringInProof_2) c0 * algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold IsDomainSubringCondition at matroidInProof_6
  obtain ⟨D, hD1, hD2Impl⟩ := @matroidInProof_6 inferInstance
  haveI : Nonempty T1 := ⟨⟨matroidInProof_10.choose, matroidInProof_10.choose_spec⟩⟩
  have hDt : ∀ i : T1, D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := hD2Impl _ h0
    rw [IsScalarTower.algebraMap_apply ℂ subringInProof_2 (FractionRing subringInProof_2)] at hc
    have hc2Impl := hInjectiveEqSubtype_5 hc
    obtain ⟨s, s', hss⟩ := hByIdentity_510 i (Finset.disjoint_left.1 disjointInProof_24 i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : IooCarrier → ℂ) s / 12 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s) hc2Impl
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : IooCarrier → ℂ) s' / 12 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s') hc2Impl
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup i) ^ 3 ≠
      algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := hInjectiveEqSubtype_5 h0
    have h2 : (FixMemMvPolynomialSymplecticGroup i : IooCarrier → ℂ) s0 ^ 3 = (StarCastGtCondition i : IooCarrier → ℂ) s0 ^ 2 :=
      congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have hEqImpl : ∀ i : T1,
      D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (InrGtCondition i)) = D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i)) *
        (algebraMap subringInProof_2 (FractionRing subringInProof_2) (InrGtCondition i) ^ 2 - algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup i)) ∧
      D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup i)) = D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i)) *
        (4 * (algebraMap subringInProof_2 (FractionRing subringInProof_2) (InrGtCondition i) * algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup i) -
          algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition i))) ∧
      D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition i)) = D (algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i)) *
        (6 * (algebraMap subringInProof_2 (FractionRing subringInProof_2) (InrGtCondition i) * algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition i) -
          algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [algebraMapIdentity_36 D hD1 (InrGtCondition i) (tA i) (InrGtCondition i ^ 2 - FixMemMvPolynomialSymplecticGroup i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [algebraMapIdentity_36 D hD1 (FixMemMvPolynomialSymplecticGroup i) (tA i) (algebraMap ℂ subringInProof_2 4 * (InrGtCondition i * FixMemMvPolynomialSymplecticGroup i - StarCastGtCondition i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [algebraMapIdentity_36 D hD1 (StarCastGtCondition i) (tA i) (algebraMap ℂ subringInProof_2 6 * (InrGtCondition i * StarCastGtCondition i - FixMemMvPolynomialSymplecticGroup i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, UnlikelyIntersections.jInvariant (fun j : T1 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup j))
      (fun j : T1 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition j)) i =
        algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i) := fun i =>
    algebraMapIdentity_512 (FixMemMvPolynomialSymplecticGroup i) (StarCastGtCondition i) (SubalgebraIsDomainCondition i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases matroidInProof_4 ℂ (FractionRing subringInProof_2) D hD2Impl T1 (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i))
      (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (InrGtCondition i)) (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup i))
      (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition i)) hDt hQR hEqImpl with hA | ⟨i, k, hik, hr1, hr2Impl⟩
  · have hrx : Set.range (UnlikelyIntersections.jInvariant (fun j : T1 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (FixMemMvPolynomialSymplecticGroup j))
        (fun j : T1 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (StarCastGtCondition j))) =
          (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := cardBound_240 T subgroupEquiv_3 a subgroupInProof_8 g z inlInProof depInProof_133 hMatroid J hJImpl Z hZImpl
    have htS : Set.range (fun i : T1 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i) ∈
          M.closure {algebraMap subringInProof_2 (FractionRing subringInProof_2) (Z i)} := by
        apply uMemAlgebraicIndependent
        rw [httImpl]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have hrtImpl : UnlikelyIntersections.setTrdeg ℂ (Set.range fun i : T1 => algebraMap subringInProof_2 (FractionRing subringInProof_2) (tA i)) ≤
        1 + ((T.card - ((J \ subgroupEquiv_3).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add hrtImpl le_rfl)
    generalize UnlikelyIntersections.setTrdeg ℂ ((fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 hr2Impl
    obtain ⟨H, hH0, hHe⟩ := hNeMvPolynomial_2 _ _ hr1
    rw [httImpl, httImpl] at hHe
    obtain ⟨H', hValuePos_6, hNhds⟩ := mvPolynomialDistinct_26 c0 hc0 _ _ H hH0 hHe
    rw [valueEqZero_948] at hNhds
    obtain ⟨G, hG0Impl, logSc⟩ := hNeMvPolynomial_2 _ _ hr2Impl
    rw [hxx, hxx, valueEqZero_948] at logSc
    obtain ⟨N, -, hN⟩ := coefficientNormInProof (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (hByIdentity_510 i (Finset.disjoint_left.1 disjointInProof_24 i.2)) (hByIdentity_510 k (Finset.disjoint_left.1 disjointInProof_24 k.2))
      H' G hValuePos_6 hG0Impl hNhds (fun s => by rw [hZImpl, hZImpl, ← iooCarrier_6, ← iooCarrier_6]; exact logSc s)
    refine hAevalEqPow i i.2 k k.2 hik' N (icc_23 matroidInProof_3 N _ _
      (continuousOnGtIcc_2 hJ1 _ (hzAImpl i).1 (fun t ht => himImpl t ht i))
      (continuousOnGtIcc_2 hJ1 _ (hzAImpl k).1 (fun t ht => himImpl t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [hZImpl, hZImpl] at h5
    exact h5

theorem subgroupInProof_36 (matroidInProof_9 : UnlikelyIntersections.S.StdCondition) (matroidInProof_5 : UnlikelyIntersections.S.MvPolynomialAevalCondition_26) (matroidInProof_13 : IsDomainSubringCondition_2) (matroidInProof_14 : SubringIooCarrierCondition) (matroidInProof_6 : IsDomainSubringCondition)
    (matroidInProof_11 : SubringIooCarrierCondition_2) (matroidInProof_2 : MatrixMvPolynomialCondition_3) (coefficientNormInProof : LieCastCondition) (subgroupInProof_18 : PrimesSubCondition) (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (matroidInProof_3 : JInvariantUnlikelyIntersections.J.PolynomialEvalEvalCondition)
    (matroidInProof_8 : JInvariantUnlikelyIntersections.J.GcdCondition_4) : subgroupInProof_7 := by
  intro matroidInProof_4 n K0 hFG T subgroupEquiv_3 a subgroupInProof_8 g z inlInProof depInProof_133 subgroupSubgroupEquiv_5 hz0Impl
  classical
  haveI : IsDomain subringInProof_2 := matroidInProof_13
  haveI : FaithfulSMul ℂ (FractionRing subringInProof_2) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing subringInProof_2)).2
      (algebraMap ℂ (FractionRing subringInProof_2)).injective
  have hMatroid := subgroupSubgroupEquiv_5
  obtain ⟨-, hzAImpl, hnc, hptImpl, -⟩ := subgroupSubgroupEquiv_5
  have himImpl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((hptImpl t ht).2 i).1
  have hIoo : ∀ s : IooCarrier, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have hInjectiveEqSubtype_5 := IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2)
  let Z : Fin n → subringInProof_2 := fun i => ⟨fun s => z s i, analyticOnNhdIooMem _ (hzAImpl i).2⟩
  have hZImpl : ∀ i s, (Z i : IooCarrier → ℂ) s = z s i := fun _ _ => rfl
  let SubalgebraIsDomainCondition : Fin n → subringInProof_2 := fun i => ⟨fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (z s i), analyticOnNhdIooMem _ (fun t ht =>
    analyticAtGt_58 hJ1 _ t ((hzAImpl i).2 t ht) (himImpl t (Set.Ioo_subset_Icc_self ht) i))⟩
  have iooCarrier_6 : ∀ i s, (SubalgebraIsDomainCondition i : IooCarrier → ℂ) s = UnlikelyIntersections.upperHalfPlaneOfComplex (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have hJImpl : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have hJne : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, hNeInProof⟩ := hnc
    apply hNeInProof
    funext i
    exact (hJImpl i).1 (h ▸ Finset.mem_univ i) t ht
  have hIooCarrier : ∀ i, i ∉ J → ∃ s s' : IooCarrier, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [hJImpl]
    exact icc_18 (hzAImpl i).1 hc
  let subalgebraInProof_9 : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)) (UnlikelyIntersections.upperHalfPlaneOfComplex (z t k))
  obtain ⟨T1, matInProof_8, hIdealDistinctUniv_2, hIdealDistinctUniv⟩ := idealDistinct (Finset.univ \ J) subalgebraInProof_9
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => matroidInProof_8 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => discriminantInProof_5 (himImpl t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)) (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i))))
  have disjointInProof_24 : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi hIMemRange
    exact (Finset.mem_sdiff.1 (matInProof_8 hi)).2 hIMemRange
  have matroidInProof_10 : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact hJne (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := hIdealDistinctUniv i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have hAevalEqPow : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)) (UnlikelyIntersections.upperHalfPlaneOfComplex (z t k)) :=
    fun i hi k hk hik N hN => hIdealDistinctUniv_2 i hi k hk hik ⟨N, hN⟩
  have polynomialPadicAlgCl_2 := cardBound_282 matroidInProof_4 matroidInProof_6 matroidInProof_2 coefficientNormInProof matroidInProof_3 hJ1 T subgroupEquiv_3 a subgroupInProof_8 g z inlInProof depInProof_133 hMatroid J hJImpl T1 disjointInProof_24
    matroidInProof_10 hAevalEqPow Z SubalgebraIsDomainCondition hZImpl iooCarrier_6
  haveI : Countable (intermediateFieldInProof_57 K0 inlInProof J) := countableInl K0 hFG inlInProof J
  obtain ⟨s0, hs0⟩ := ncardEqAlgebraMap matroidInProof_14 (intermediateFieldInProof_57 K0 inlInProof J) SubalgebraIsDomainCondition
  let x0 : Fin n → ℂ := fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (intermediateFieldInProof_57 K0 inlInProof J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) p = 0 := by
    intro p
    rw [mvPolynomialIdentity_525, valueEqZero_903]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have hInlIdentity_66 := matroidInProof_5 (intermediateFieldInProof_57 K0 inlInProof J) ℂ (FractionRing subringInProof_2) (Fin n) x0
    (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) hiff ↑T1
  have hInlIdentity_62 := matroidInProof_9 (intermediateFieldInProof_57 K0 inlInProof J) ℂ (FractionRing subringInProof_2)
    ((fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (intermediateFieldInProof_57 K0 inlInProof J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have hMemCoeIdentity_3 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have hEquivPerm_2 : (I.card : ℕ∞) = UnlikelyIntersections.setTrdeg (intermediateFieldInProof_57 K0 inlInProof J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have hAlgebraMapIdentity_157 : UnlikelyIntersections.setTrdeg ℂ ((fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    hInlIdentity_62.trans (hInlIdentity_66.symm.trans hEquivPerm_2.symm).le
  have hindep : AlgebraicIndependent (intermediateFieldInProof_57 K0 inlInProof J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have hclImpl : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (intermediateFieldInProof_57 K0 inlInProof J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (intermediateFieldInProof_57 K0 inlInProof J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have hIneImpl : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := matroidInProof_10
    have hKLeJ : k ∉ J := Finset.disjoint_left.1 disjointInProof_24 hk
    have hIooCarrier_2 := (matroidInProof_2 (Z k : IooCarrier → ℂ) (Z k).2 (fun s => himImpl s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := hIooCarrier_2 (hIooCarrier k hKLeJ)
    have htrImpl : Transcendental ℂ (SubalgebraIsDomainCondition k) := matroidInProof_11 (SubalgebraIsDomainCondition k) ⟨s, s', hss⟩
    have ringKrullDimInProof : Transcendental ℂ (algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition k)) :=
      (transcendental_algebraMap_iff hInjectiveEqSubtype_5).2 htrImpl
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing subringInProof_2)).Indep
        {algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr ringKrullDimInProof
    have hsub : {algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition k)} ⊆
        (fun i => algebraMap subringInProof_2 (FractionRing subringInProof_2) (SubalgebraIsDomainCondition i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans hAlgebraMapIdentity_157
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have hAlgebraicClosureIdentity_10 : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ intermediateFieldInProof_57 K0 inlInProof J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have hInlIdentity_67 : ∀ i ∈ J, inlInProof i ∈ intermediateFieldInProof_57 K0 inlInProof J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have hInlIdentity_35 : ∀ i ∈ J, x0 i = inlInProof i := by
    intro i hi
    show UnlikelyIntersections.upperHalfPlaneOfComplex (z s0 i) = inlInProof i
    rw [(hJImpl i).1 hi s0 (hIoo s0)]
    exact congrFun hz0Impl i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (intermediateFieldInProof_57 K0 inlInProof J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases hIMemRange : i ∈ J
    · rw [algebraicIndependentIffIsAlgebraic_2]
      have hmem : x0 i ∈ IntermediateField.adjoin (intermediateFieldInProof_57 K0 inlInProof J) (x0 '' ↑I) := by
        rw [hInlIdentity_35 i hIMemRange]
        exact IntermediateField.algebraMap_mem _ (⟨inlInProof i, hInlIdentity_67 i hIMemRange⟩ : intermediateFieldInProof_57 K0 inlInProof J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (intermediateFieldInProof_57 K0 inlInProof J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := hIdealDistinctUniv i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hIMemRange⟩)
      have h1 : DiscriminantCondition N (x0 k) (x0 i) := matroidInProof_8 _ _ _ (hN s0 (hIoo s0))
      have h2 := isAlgebraicIntermediateField_11 (intermediateFieldInProof_57 K0 inlInProof J) hAlgebraicClosureIdentity_10 _ _ (subgroupInProof_18 N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (intermediateFieldInProof_57 K0 inlInProof J) ℂ).closure {x0 k} :=
        (algebraicIndependentIffIsAlgebraic_2 _ _).2 h2
      exact (AlgebraicIndependent.matroid (intermediateFieldInProof_57 K0 inlInProof J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (hclImpl k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (intermediateFieldInProof_57 K0 inlInProof J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval inlInProof F = 0 := by
    intro F hF0
    have hallImpl := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => continuousOnGtIcc_2 hJ1 _ (hzAImpl i).1 (fun t ht => himImpl t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (intermediateFieldInProof_57 K0 inlInProof J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := icc_15 hyc continuousOn_const (fun t ht => hallImpl ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : inlInProof = y 0 := hz0Impl.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, hJImpl, hJne, disjointInProof_24, ?_, hAevalEqPow, hMemCoeIdentity_3, hIneImpl, ?_, (hptImpl s0 (hIoo s0)).1, hInlIdentity_35,
    hindep, fun i => (algebraicIndependentIffIsAlgebraic_2 _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := hIdealDistinctUniv i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have hNormLeT : ((J \ subgroupEquiv_3).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (depInProof_133.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have hXc := Finset.card_le_card hNormLeT
    have h1 := polynomialPadicAlgCl_2.trans (add_le_add le_rfl hAlgebraMapIdentity_157)
    norm_cast at h1
    omega

end

end UnlikelyIntersections.Z.IsBasisEncardEqTwoTheory
