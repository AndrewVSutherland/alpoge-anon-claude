module
public import P.Framework.GaussianModels.CentralLimitModels.MoveMulCarry

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → PartitionPath MixedAlphabetIndex)

theorem infinitePlaceIdentity_3 {ξ : ℝ} (hξ : 0 < ξ) : (PartitionPath.mprInProof s y).dilate ξ = PartitionPath.mprInProof s fun a => (y a).dilate ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, PartitionPath.aevalIffIdentity_6 hξ]
  | @insert a s ha ih => rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, PartitionPath.addEqMul_14 hξ, ih]

theorem finsuppEqSum_10 (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) : (PartitionPath.mprInProof s y).move g = PartitionPath.mprInProof s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, PartitionPath.aevalIffIdentity_2]
  | @insert a s ha ih => rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, PartitionPath.move_add, ih]

theorem supCongrInfCongrEq {s : Finset A} {y y' : A → PartitionPath MixedAlphabetIndex} (h : ∀ a ∈ s, y a = y' a) :
    PartitionPath.mprInProof s y = PartitionPath.mprInProof s y' := by
  funext τ
  simp only [PartitionPath.mprInProof]
  rw [Finset.sup_congr rfl fun a ha => congrFun (h a ha) τ, Finset.inf_congr rfl fun a ha => congrFun (h a ha) τ]

theorem unionIdentity_11 [DecidableEq A] (s' : Finset A) :
    PartitionPath.mprInProof (s ∪ s') y = (PartitionPath.mprInProof s y).add (PartitionPath.mprInProof s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [PartitionPath.mprInProof, PartitionPath.add, hτ, Finset.sup_union, Finset.inf_union]

theorem imageIdentity_3 [DecidableEq A'] (e : A → A') (y : A' → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s.image e) y = PartitionPath.mprInProof s fun a => y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [PartitionPath.mprInProof, hτ, Finset.sup_image, Finset.inf_image, Function.comp_def]

theorem rangeIdentity_74 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s.sigma t) y = PartitionPath.mprInProof s fun a => PartitionPath.mprInProof (t a) fun b => y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [PartitionPath.mprInProof, hτ, Finset.sup_sigma, Finset.inf_sigma]

theorem iteTrueIteFalseGt (t : Finset A') (y : A × A' → PartitionPath MixedAlphabetIndex) :
    PartitionPath.mprInProof (s ×ˢ t) y = PartitionPath.mprInProof s fun a => PartitionPath.mprInProof t fun b => y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [PartitionPath.mprInProof, hτ, Finset.sup_product_left, Finset.inf_product_left]

variable {s y} {B : A → Finset MixedAlphabetIndex}

theorem normIdentity_21 (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (PartitionPath.mprInProof s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := PartitionPath.normIdentity_21 s y B h hd

theorem matrixIdentity_413 (W : PosMoveAddData) (h : ∀ a ∈ s, (y a).IsFiltrationOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.matrixInProof_44 (PartitionPath.mprInProof s y) = PartitionPath.mprInProof s fun a => W.matrixInProof_44 (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, W.matrixEqZero_19]
  | @insert a s ha ih =>
    have h' : ∀ b ∈ s, (y b).IsFiltrationOn (B b) := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb =>
      hd (by simp) (by simp [hb]) fun hab => ha (hab ▸ hb)
    rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, W.matrixIdentity_224 (h a (mem_insert_self a s)) (PartitionPath.biUnionInProof s y B h' hd') hdis,
      ih h' hd']
end Sum

variable {m : ℕ}

structure MvPolynomialDenCondition (I : Fin m → Finset MixedAlphabetIndex) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex
  B : A → Finset MixedAlphabetIndex
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, NullConditionMoveCondition (φ a) (I (j a)) (B a)
  disjointSpan : (s : Set A).PairwiseDisjoint B

namespace MvPolynomialDenCondition
variable {I : Fin m → Finset MixedAlphabetIndex} {A A' : Type} (𝓕 : MvPolynomialDenCondition I A) {t : Finset A} {x : Fin m → PartitionPath MixedAlphabetIndex}

def matrixInProof_44 (t : Finset A) (x : Fin m → PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.mprInProof t fun a => (𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)

private theorem evalIff_41 (hx : ∀ j, (x j).IsFiltrationOn (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)).IsFiltrationOn (𝓕.B a) :=
  ((𝓕.copy a ha).moveInProof (hx _)).evalIff (𝓕.pos a ha)

theorem matrixBiUnion (hx : ∀ j, (x j).IsFiltrationOn (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.matrixInProof_44 t x).IsFiltrationOn (t.biUnion 𝓕.B) :=
  PartitionPath.biUnionInProof t _ 𝓕.B (fun _ ha => 𝓕.evalIff_41 hx (ht ha)) (𝓕.disjointSpan.subset (coe_subset.2 ht))

theorem matrixEqNorm_2 (hx : ∀ j, (x j).IsFiltrationOn (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.matrixInProof_44 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold matrixInProof_44
  rw [normIdentity_21 (fun _ ha => 𝓕.evalIff_41 hx (ht ha)) (𝓕.disjointSpan.subset (coe_subset.2 ht))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc := 𝓕.copy a (ht ha)
  rw [PartitionPath.IsFinitelySupportedFiltration.evalIffEqNorm ⟨_, hc.moveInProof (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem matrixIdentity_290 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → PartitionPath MixedAlphabetIndex) :
    𝓕.matrixInProof_44 𝓕.s x = (𝓕.matrixInProof_44 t x).add (𝓕.matrixInProof_44 (𝓕.s \ t) x) := by
  unfold matrixInProof_44
  rw [← PairwiseDisjointMemSigmaTheory.unionIdentity_11, union_sdiff_of_subset ht]

theorem disjointBiUnion [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha => (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.disjointSpan (ht ha) hb'.1 fun hab => hb'.2 (hab ▸ ha)

theorem moveIdentity_8 [DecidableEq A'] (𝓖 : MvPolynomialDenCondition I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsRenaming g ∧ ∀ x : Fin m → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (I j)) →
      (𝓕.matrixInProof_44 t x).move g = 𝓖.matrixInProof_44 (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := moveIdentity_22 (s := t) (I := fun a => I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a => 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a => 𝓖.B (e a))
    (fun a ha => 𝓕.copy a (ht ha))
    (fun a ha => by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.disjointSpan.subset (coe_subset.2 ht))
    (fun a ha b hb hab => 𝓖.disjointSpan (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx => ?_⟩
  unfold matrixInProof_44
  rw [finsuppEqSum_10, PairwiseDisjointMemSigmaTheory.imageIdentity_3]
  refine PairwiseDisjointMemSigmaTheory.supCongrInfCongrEq fun a ha => ?_
  rw [PartitionPath.evalIffEqMove, hφ a ha _ (hx _), hj a ha, hw a ha]
end MvPolynomialDenCondition

private theorem disjointImage {I I' : Finset MixedAlphabetIndex} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity c)) (I'.image (MixedAlphabetIndex.supIdentity c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have heImpl : ((n'.1, Nat.pair c' n'.2) : ℕ × ℕ) = (n.1, Nat.pair c n.2) := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj heImpl
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : PosMoveAddData) (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}

theorem univGtImage : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (MixedAlphabetIndex.supIdentity a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact disjointImage (Or.inl (c.pairwise_disjoint_blocks fun h1 => hab (Prod.ext h1 h)))
  · exact disjointImage (Or.inr h)

def subInProof_9 : MvPolynomialDenCondition c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := PartitionPath.mvPolynomialIffAeval_2 a.2
  B a := (c.I a.1).image (MixedAlphabetIndex.supIdentity a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := imageSupIdentity_2 _ _
  disjointSpan := univGtImage W c

theorem matrixIdentity_354 (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    W.matrixInProof_44 (PartitionPath.listSum (List.ofFn x)) = (subInProof_9 W c).matrixInProof_44 (subInProof_9 W c).s x := by
  rw [PartitionPath.ofFnEqUniv, matrixIdentity_413 W (B := c.I) (fun j _ => hx j) (fun _ _ _ _ hab => c.pairwise_disjoint_blocks hab)]
  unfold MvPolynomialDenCondition.matrixInProof_44
  rw [show (subInProof_9 W c).s = univ ×ˢ W.s from rfl, PairwiseDisjointMemSigmaTheory.iteTrueIteFalseGt]
  rfl

theorem pairwiseDisjointGtImage_2 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (MixedAlphabetIndex.supIdentity a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine disjointImage (Or.inl (@c.pairwise_disjoint_copies ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact disjointImage (Or.inr hn)

theorem valuePos_112 (j : Fin m) : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def existsSubalgebraAlgebraicIndependent : MvPolynomialDenCondition c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).mvPolynomialIffAeval_2 a.2.2
  B a := (c.I' a.1 a.2.1).image (MixedAlphabetIndex.supIdentity a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (valuePos_112 c _)
  copy a _ := (imageSupIdentity_2 a.2.2 _).comp (moveInProof_4 c a.1 a.2.1)
  disjointSpan := pairwiseDisjointGtImage_2 c _

theorem matrixIdentity_338 (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) : W.matrixInProof_44 (c.pow x) = (existsSubalgebraAlgebraicIndependent W c).matrixInProof_44 (existsSubalgebraAlgebraicIndependent W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).dilate (1 / √(c.q a.1))).IsFiltrationOn (c.I' a.1 a.2) :=
    fun a _ => ((moveInProof_4 c a.1 a.2).moveInProof (hx a.1)).evalIff (valuePos_112 c a.1)
  have hpowImpl : c.pow x = PartitionPath.mprInProof univ fun a : Σ j, Fin (c.q j) =>
      ((x a.1).move (c.g a.1 a.2).1).dilate (1 / √(c.q a.1)) := by
    unfold BlockCopies.pow
    rw [PartitionPath.ofFnEqUniv, ← univ_sigma_univ, PairwiseDisjointMemSigmaTheory.rangeIdentity_74]
    refine PairwiseDisjointMemSigmaTheory.supCongrInfCongrEq fun j _ => ?_
    rw [PartitionPath.ofFnEqUniv, infinitePlaceIdentity_3 _ _ (valuePos_112 c j)]
  rw [hpowImpl, matrixIdentity_413 W hy fun _ _ _ _ hab => c.pairwise_disjoint_copies hab]
  unfold MvPolynomialDenCondition.matrixInProof_44
  rw [show (existsSubalgebraAlgebraicIndependent W c).s = univ.sigma fun _ => univ ×ˢ W.s from rfl, PairwiseDisjointMemSigmaTheory.rangeIdentity_74, ← univ_sigma_univ,
    PairwiseDisjointMemSigmaTheory.rangeIdentity_74]
  refine PairwiseDisjointMemSigmaTheory.supCongrInfCongrEq fun j _ => ?_
  rw [PairwiseDisjointMemSigmaTheory.iteTrueIteFalseGt]
  refine PairwiseDisjointMemSigmaTheory.supCongrInfCongrEq fun k _ => ?_
  rw [W.matrixIdentity_210 (valuePos_112 c j), PosMoveAddData.matrixInProof_44, infinitePlaceIdentity_3 _ _ (valuePos_112 c j)]
  refine PairwiseDisjointMemSigmaTheory.supCongrInfCongrEq fun n _ => ?_
  rw [PartitionPath.evalIffIdentity, mul_comm]
  rfl

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
