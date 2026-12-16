module
public import P.Framework.GaussianModelRealization.PartitionPaths.ExistsContContinuous
public import P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false

def MixedAlphabetIndex.pairIndicatorIdentity (n : MixedAlphabetIndex) (j : ℕ) : BinaryIndex := Nat.pair (Nat.pair n.1 n.2) j
def MixedAlphabetIndex.indicatorIdentity_2 (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.pairIndicatorIdentity j) : ℕ) * 2 ^ (k - 1 - j)

namespace ClassDefReducibilityWarnTheory
def equivArrowCongr (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem indicatorIdentityIdentity_10 (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) :
    MixedAlphabetIndex.indicatorIdentity_2 k ω n = equivArrowCongr k fun j => ω (n.pairIndicatorIdentity j) := by
  rw [MixedAlphabetIndex.indicatorIdentity_2, Finset.sum_range fun j => (ω (n.pairIndicatorIdentity j) : ℕ) * 2 ^ (k - 1 - j), equivArrowCongr,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.pairIndicatorIdentity (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem indicatorIdentityLtPow (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) : MixedAlphabetIndex.indicatorIdentity_2 k ω n < 2 ^ k :=
  indicatorIdentityIdentity_10 k ω n ▸ Fin.isLt _
end ClassDefReducibilityWarnTheory

theorem MixedAlphabetIndex.sizeStrictBound (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) :
    CoordinateAlphabet.size n * MixedAlphabetIndex.indicatorIdentity_2 k ω n / 2 ^ k < CoordinateAlphabet.size n := by
  have h2 := CoordinateAlphabet.two_le n
  have hd := ClassDefReducibilityWarnTheory.indicatorIdentityLtPow k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def MixedAlphabetIndex.approx (k : ℕ) (ω : SampleSpace BinaryIndex) : SampleSpace MixedAlphabetIndex := fun n => ⟨_, MixedAlphabetIndex.sizeStrictBound k ω n⟩
def MixedAlphabetIndex.submoduleCard_2 (k : ℕ) (I : Finset MixedAlphabetIndex) : Finset BinaryIndex := I.biUnion fun n =>
    (Finset.range k).image n.pairIndicatorIdentity
def PartitionPath.pull (k : ℕ) (x : PartitionPath MixedAlphabetIndex) : PartitionPath BinaryIndex :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (MixedAlphabetIndex.approx k) (x t)

namespace ClassDefReducibilityWarnTheory
open ContinuousDifferentiableCondition
variable {I I' : Finset MixedAlphabetIndex} {J : Finset BinaryIndex} {k k' : ℕ}

theorem nIdentity_13 {n n' : MixedAlphabetIndex} {j j' : ℕ} (h : n.pairIndicatorIdentity j = n'.pairIndicatorIdentity j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem submoduleCardIff {b : BinaryIndex} : b ∈ MixedAlphabetIndex.submoduleCard_2 k I ↔ ∃ n ∈ I, ∃ j < k, n.pairIndicatorIdentity j = b := by
  simp only [MixedAlphabetIndex.submoduleCard_2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem submoduleCardInclusion (hk : k ≤ k') (hI : I ⊆ I') : MixedAlphabetIndex.submoduleCard_2 k I ⊆ MixedAlphabetIndex.submoduleCard_2 k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := submoduleCardIff.1 hb
  exact submoduleCardIff.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem valuationBoundLeSetoid (hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ J) : coordinatePartition J ≤
    Setoid.comap (MixedAlphabetIndex.approx k) (coordinatePartition I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, ElimCondition.valuationBoundIff]
  intro n hn
  have hd : MixedAlphabetIndex.indicatorIdentity_2 k ω n = MixedAlphabetIndex.indicatorIdentity_2 k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [ElimCondition.valuationBoundIff.1 h _ (hJImpl (submoduleCardIff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [MixedAlphabetIndex.approx, hd])

def sizeInProof_3 {N : Type} [CoordinateAlphabet N] [DecidableEq N] (J : Finset N) (p : SampleSpace N → Prop) : ℝ :=
  degreeOfEqMinpoly fun a : (n : J) → Fin (CoordinateAlphabet.size (n : N)) => p (extendByZero J a)

private def cardGt_9 (hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.pairIndicatorIdentity j, hJImpl (submoduleCardIff.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem surjectiveCardGt (hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ J) : Function.Surjective (cardGt_9 hJImpl) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.pairIndicatorIdentity p.2, hJImpl (submoduleCardIff.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := nIdentity_13 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem indicatorIdentityEqCardGt (hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ J) (a : J → Fin 2) (i : I) :
    MixedAlphabetIndex.indicatorIdentity_2 k (extendByZero J a) i = equivArrowCongr k (cardGt_9 hJImpl a i) := by
  rw [indicatorIdentityIdentity_10]
  congr 2
  funext j
  have hb : (i : MixedAlphabetIndex).pairIndicatorIdentity j ∈ J := hJImpl (submoduleCardIff.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [extendByZero, cardGt_9, hb]

private theorem univEqRange_5 (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem sizeEqProd (hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ J) (p : MixedAlphabetIndex → ℕ → Prop) :
    sizeInProof_3 J (fun ω => ∀ n ∈ I, p n (MixedAlphabetIndex.indicatorIdentity_2 k ω n)) = ∏ n ∈ I, degreeOfEqMinpoly fun d : Fin (2 ^ k) =>
        p n d := by
  show degreeOfEqMinpoly (fun a : J → Fin 2 => ∀ n ∈ I, p n (MixedAlphabetIndex.indicatorIdentity_2 k (extendByZero J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (MixedAlphabetIndex.indicatorIdentity_2 k (extendByZero J a) n)) ↔
      ∀ i : I, p i (equivArrowCongr k (cardGt_9 hJImpl a i)) := fun a =>
    ⟨fun h i => indicatorIdentityEqCardGt hJImpl a i ▸ h i i.2, fun h n hn =>
        indicatorIdentityEqCardGt hJImpl a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [propextSubmoduleEq key]
  refine (fibInlIdentityGt (cardGt_9 hJImpl) (surjectiveCardGt hJImpl) fun c => ∀ i : I,
      p i (equivArrowCongr k (c i))).trans ?_
  refine (inlIdentityCardCongrGt (Equiv.piCongrRight fun _ : I => equivArrowCongr k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (prodIdentity_20 fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => degreeOfEqMinpoly fun d : Fin (2 ^ k) => p n d)

private theorem mulIffAdd_2 {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem mulEqAdd_68 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : degreeOfEqMinpoly (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [univEqRange_5 m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, mulIffAdd_2 hm hq]
    omega
  rw [inlIdentity_3, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem tendstoEqAtTop {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => degreeOfEqMinpoly fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [mulEqAdd_68 (by positivity : 0 < 2 ^ k) hc]

theorem tendstoSize (I : Finset MixedAlphabetIndex) (dimInProof_29 : SampleSpace MixedAlphabetIndex) :
    Tendsto (fun k => sizeInProof_3 (MixedAlphabetIndex.submoduleCard_2 k I) fun ω => coordinatePartition I (MixedAlphabetIndex.approx k ω) dimInProof_29) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) := by
  have h : ∀ k, sizeInProof_3 (MixedAlphabetIndex.submoduleCard_2 k I) (fun ω => coordinatePartition I (MixedAlphabetIndex.approx k ω) dimInProof_29) =
      ∏ n ∈ I, degreeOfEqMinpoly fun d : Fin (2 ^ k) => CoordinateAlphabet.size n * (d : ℕ) / 2 ^ k = dimInProof_29 n := fun k =>
    (propextSubmoduleEq fun a => by simp only [ElimCondition.valuationBoundIff, Fin.ext_iff, MixedAlphabetIndex.approx]).trans
      (sizeEqProd subset_rfl fun n d => CoordinateAlphabet.size n * d / 2 ^ k = dimInProof_29 n)
  have hc : (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) : ℝ) =
      ∏ n ∈ I, 1 / (CoordinateAlphabet.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (CoordinateAlphabet.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => tendstoEqAtTop (dimInProof_29 n).isLt).congr fun k => (h k).symm

theorem indicatorIdentityIdentity_13 (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) :
    MixedAlphabetIndex.indicatorIdentity_2 (k + 1) ω n = 2 * MixedAlphabetIndex.indicatorIdentity_2 k ω n + ω (n.pairIndicatorIdentity k) := by
  simp only [MixedAlphabetIndex.indicatorIdentity_2, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem indicatorIdentityBound_4 (k i : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) : MixedAlphabetIndex.indicatorIdentity_2 k ω n * 2 ^ i ≤
    MixedAlphabetIndex.indicatorIdentity_2 (k + i) ω n ∧
    MixedAlphabetIndex.indicatorIdentity_2 (k + i) ω n < (MixedAlphabetIndex.indicatorIdentity_2 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, indicatorIdentityIdentity_13, pow_succ]
    have hb : (ω (n.pairIndicatorIdentity (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem rangeBound_35 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem sizeBound_26 (hk : k ≤ k') {n : MixedAlphabetIndex} (hJImpl : MixedAlphabetIndex.submoduleCard_2 k {n} ⊆ J) :
    sizeInProof_3 J (fun ω => MixedAlphabetIndex.approx k ω n ≠ MixedAlphabetIndex.approx k' ω n) ≤ CoordinateAlphabet.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => CoordinateAlphabet.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : SampleSpace BinaryIndex, MixedAlphabetIndex.approx k ω n ≠ MixedAlphabetIndex.approx (k + i) ω n →
      CoordinateAlphabet.size n * MixedAlphabetIndex.indicatorIdentity_2 k ω n / 2 ^ k ≠
          CoordinateAlphabet.size n * (MixedAlphabetIndex.indicatorIdentity_2 k ω n + 1) / 2 ^ k := by
    intro ω hNeInProof heq
    obtain ⟨h1, h2⟩ := indicatorIdentityBound_4 k i ω n
    refine hNeInProof (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [MixedAlphabetIndex.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (CoordinateAlphabet.size n) h2.le
      linarith
  calc sizeInProof_3 J (fun ω => MixedAlphabetIndex.approx k ω n ≠ MixedAlphabetIndex.approx (k + i) ω n)
      ≤ sizeInProof_3 J (fun ω => ∀ m ∈ ({n} : Finset MixedAlphabetIndex), CoordinateAlphabet.size n * MixedAlphabetIndex.indicatorIdentity_2 k ω m / 2 ^ k ≠
          CoordinateAlphabet.size n * (MixedAlphabetIndex.indicatorIdentity_2 k ω m + 1) / 2 ^ k) :=
        measureRealMonoSubmoduleLe fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = degreeOfEqMinpoly fun d : Fin (2 ^ k) => CoordinateAlphabet.size n * (d : ℕ) / 2 ^ k ≠
        CoordinateAlphabet.size n * (d + 1) / 2 ^ k :=
        (sizeEqProd hJImpl fun _ d => CoordinateAlphabet.size n * d / 2 ^ k ≠
            CoordinateAlphabet.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ CoordinateAlphabet.size n / 2 ^ k := by
        rw [inlIdentity_3, univEqRange_5 (2 ^ k) fun d => CoordinateAlphabet.size n * d / 2 ^ k ≠
            CoordinateAlphabet.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := rangeBound_35 hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem sizeBound_11 (hk : k ≤ k') (hJImpl : MixedAlphabetIndex.submoduleCard_2 k I ⊆ J) :
    sizeInProof_3 J (fun ω => ¬ coordinatePartition I (MixedAlphabetIndex.approx k ω) (MixedAlphabetIndex.approx k' ω)) ≤
        (∑ n ∈ I, CoordinateAlphabet.size n : ℝ) / 2 ^ k := by
  calc sizeInProof_3 J (fun ω => ¬ coordinatePartition I (MixedAlphabetIndex.approx k ω) (MixedAlphabetIndex.approx k' ω))
      ≤ ∑ n ∈ I, sizeInProof_3 J fun ω => MixedAlphabetIndex.approx k ω n ≠ MixedAlphabetIndex.approx k' ω n := by
        refine (measureRealMonoSubmoduleLe fun a h => ?_).trans
          (sumBound_4 I fun n a => MixedAlphabetIndex.approx k (extendByZero J a) n ≠ MixedAlphabetIndex.approx k' (extendByZero J a) n)
        simpa [ElimCondition.valuationBoundIff] using h
    _ ≤ ∑ n ∈ I, (CoordinateAlphabet.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        sizeBound_26 hk ((submoduleCardInclusion le_rfl (Finset.singleton_subset_iff.2 hn)).trans hJImpl)
    _ = _ := by simp [Finset.sum_div]

end ClassDefReducibilityWarnTheory
end ArithmeticProofFramework
