import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private theorem mulIdentity_887 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

private theorem subIdentity_268 {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl

private theorem sumIdentity_638 {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x

private theorem shiftEqMonomial {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    addMonoidEndInProof_6 τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl

private theorem powEqAdd_26 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((addMonoidEndInProof_6 τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, mulIdentity_887, ih _ i (by omega), shiftEqMonomial,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))

private theorem powEqF_3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, mulIdentity_887, hf, ih]

private theorem powIdentity_1118 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((addMonoidEndInProof_6 τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (addMonoidEndInProof_6 τ d) ^ d = addMonoidEndInProof_6 τ d ^ (d - 1 - i.val) * addMonoidEndInProof_6 τ d * addMonoidEndInProof_6 τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [mulIdentity_887, mulIdentity_887, powEqAdd_26 τ d _ _ i (by omega), shiftEqMonomial,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    powEqAdd_26 τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))

private theorem powIdentityEq {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : addMonoidEndInProof_6 τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := powEqF_3 (addMonoidEndInProof_6 τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := powEqAdd_26 τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := powIdentity_1118 τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm

private theorem powIdentity_1145 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((addMonoidEndInProof_6 τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, mulIdentity_887, mulIdentity_887, ih, powIdentity_1118]

private theorem powEqOne_42 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : addMonoidEndInProof_6 τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, powIdentity_1145, hτ]
  rfl

private theorem mulEqRange_3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, addMonoidEndInProof σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [addMonoidEndInProof]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold addMonoidEndInProof
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]

private theorem mulGeomSumSubSelfEq {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (addMonoidEndInProof σ n f) = addMonoidEndInProof σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * addMonoidEndInProof σ n) f = 0 := by
    rw [addMonoidEndInProof, h1]
    rfl
  rw [mulIdentity_887, subIdentity_268, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2

private theorem mulEqSum_27 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    addMonoidEndInProof (addMonoidEndInProof_6 τ d) (d * e) f = fun _ => addMonoidEndInProof τ e (∑ j, f j) := by
  have hfix := (powIdentityEq τ d hd _ (mulGeomSumSubSelfEq _ _ (powEqOne_42 τ d e hτ) f)).1
  funext i
  rw [hfix i, mulEqRange_3]
  simp only [addMonoidEndInProof, mulIdentity_887, sumIdentity_638, Finset.sum_apply, powIdentity_1145]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powEqAdd_26 τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))

private theorem kerIff {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker

private theorem rangeIff_26 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range

private theorem kerIff_2 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [kerIff, subIdentity_268, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]

private theorem rangeIff_25 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (addMonoidEndInProof (addMonoidEndInProof_6 τ d) (d * e)).range ↔ b ∈ (addMonoidEndInProof τ e).range := by
  rw [rangeIff_26, rangeIff_26]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((mulEqSum_27 τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [mulEqSum_27 τ d e hd hτ]
    funext i
    simp [hc]

private noncomputable def kerInProof_2 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - addMonoidEndInProof_6 τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (kerIff_2 τ _).2
    (powIdentityEq τ d hd f.1 ((kerIff_2 _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (kerIff_2 _ _).2 (by
    funext i
    rw [shiftEqMonomial]
    split_ifs
    · rfl
    · exact (kerIff_2 τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((powIdentityEq τ d hd f.1 ((kerIff_2 _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl

private theorem infinitePlaceIdentity {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, addMonoidEndInProof_6 τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, addMonoidEndInProof_6 τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [shiftEqMonomial, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : addMonoidEndInProof_6 τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [shiftEqMonomial, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel

private theorem sumEqSub_7 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - addMonoidEndInProof_6 τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [subIdentity_268, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    infinitePlaceIdentity]
  abel

private theorem addLeMultiplicative {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - addMonoidEndInProof_6 τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [subIdentity_268, AddMonoid.End.one_apply, Pi.sub_apply, shiftEqMonomial]
  split_ifs with h
  · show -∑ k ∈ Finset.range i.val, F k - -∑ k ∈ Finset.range (i.val + 1), F k = f i
    rw [Finset.sum_range_succ]
    have hF : F i.val = f i := dif_pos i.isLt
    rw [hF]
    abel
  · have hi : i.val = m := by omega
    show -∑ k ∈ Finset.range i.val, F k - τ (-∑ k ∈ Finset.range 0, F k) = f i
    rw [Finset.sum_range_zero, neg_zero, map_zero, sub_zero]
    have hsum : ∑ k ∈ Finset.range (m + 1), F k = ∑ j, f j := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
    rw [hf, Finset.sum_range_succ] at hsum
    have monicInProof_34 : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← monicInProof_34, neg_eq_iff_add_eq_zero]
    exact hsum

private theorem rangeIff_29 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - addMonoidEndInProof_6 τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [rangeIff_26, rangeIff_26]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sumEqSub_7 τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - addMonoidEndInProof_6 τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sumEqSub_7, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := addLeMultiplicative τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]

private def kerInProof_6 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (addMonoidEndInProof (addMonoidEndInProof_6 τ (m + 1)) ((m + 1) * e)).ker →+ (addMonoidEndInProof τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((mulEqSum_27 τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])

theorem powEqSubmoduleField {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (addMonoidEndInProof_6 τ d) ^ (d * e) = 1 ∧ Nonempty (submoduleField (addMonoidEndInProof_6 τ d) (d * e) ≃+ submoduleField τ e) ∧
      Nonempty (KerRangeCarrier (addMonoidEndInProof_6 τ d) (d * e) ≃+ KerRangeCarrier τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨powEqOne_42 τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((addMonoidEndInProof (addMonoidEndInProof_6 τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - addMonoidEndInProof_6 τ (m + 1)).ker)
      ((addMonoidEndInProof τ e).range.addSubgroupOf (1 - τ).ker) (kerInProof_2 τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact rangeIff_25 τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (addMonoidEndInProof τ e).ker)).comp
      (kerInProof_6 τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (addMonoidEndInProof (addMonoidEndInProof_6 τ (m + 1)) ((m + 1) * e)).ker := by
        rw [kerIff, mulEqSum_27 τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have hkerImpl : (1 - addMonoidEndInProof_6 τ (m + 1)).range.addSubgroupOf
        (addMonoidEndInProof (addMonoidEndInProof_6 τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact rangeIff_29 τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq hkerImpl).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
