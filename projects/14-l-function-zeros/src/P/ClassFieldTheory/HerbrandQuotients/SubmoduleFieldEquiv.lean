import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private theorem addSubgroupOfEquiv {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

private theorem powIdentity_446 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (addMonoidEndInProof_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = addMonoidEndInProof_9 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (addMonoidEndInProof_9 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (addMonoidEndInProof_9 ^ i) (addMonoidEndInProof_9 (e a))
    rw [ih, he]

private theorem rangeIdentity_192 {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    addMonoidEndInProof τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _

private theorem rangeIdentityMapSumEq {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (addMonoidEndInProof_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = addMonoidEndInProof_9 (e a)) (n : ℕ) (a : A) :
    e (addMonoidEndInProof σA n a) = addMonoidEndInProof addMonoidEndInProof_9 n (e a) := by
  rw [rangeIdentity_192, rangeIdentity_192, map_sum]
  exact Finset.sum_congr rfl fun i _ => powIdentity_446 σA addMonoidEndInProof_9 e he i a

private theorem subIdentity_272 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (addMonoidEndInProof_9 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = addMonoidEndInProof_9 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - addMonoidEndInProof_9) (e a) := by
  change e (a - σA a) = e a - addMonoidEndInProof_9 (e a)
  rw [map_sub, he]

private theorem kerEquiv {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine addSubgroupOfEquiv f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩

private theorem kerEquiv_3 {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let natAddIdentity : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let natAddIdentity_2 : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine addSubgroupOfEquiv f.ker g.range
    (((QuotientAddGroup.mk' _).comp natAddIdentity).prod ((QuotientAddGroup.mk' _).comp natAddIdentity_2)) ?_ ?_
  · rintro ⟨q1Impl, q2Impl⟩
    induction q1Impl using QuotientAddGroup.induction_on with
    | H y1Impl =>
      induction q2Impl using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((y1Impl : A), (y2 : B)) ∈ f.ker := by
          show f ((y1Impl : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 y1Impl = 0 from y1Impl.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (natAddIdentity x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (natAddIdentity_2 x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩

theorem submoduleFieldEquiv_2 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (addMonoidEndInProof_9 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, addMonoidEndInProof_9 x.2)) (n : ℕ) :
    Nonempty (submoduleField σ n ≃+ submoduleField σA n × submoduleField addMonoidEndInProof_9 n) ∧ Nonempty (KerRangeCarrier σ n ≃+ KerRangeCarrier σA n × KerRangeCarrier addMonoidEndInProof_9 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = addMonoidEndInProof_9 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, addMonoidEndInProof σ n x = (addMonoidEndInProof σA n x.1, addMonoidEndInProof addMonoidEndInProof_9 n x.2) := fun x =>
    Prod.ext (rangeIdentityMapSumEq σ σA (AddMonoidHom.fst A B) h1 n x)
      (rangeIdentityMapSumEq σ addMonoidEndInProof_9 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - addMonoidEndInProof_9) x.2) := fun x =>
    Prod.ext (subIdentity_272 σ σA (AddMonoidHom.fst A B) h1 x)
      (subIdentity_272 σ addMonoidEndInProof_9 (AddMonoidHom.snd A B) h2 x)
  exact ⟨kerEquiv_3 (1 - σA) (addMonoidEndInProof σA n) (1 - addMonoidEndInProof_9) (addMonoidEndInProof addMonoidEndInProof_9 n) (1 - σ) (addMonoidEndInProof σ n) hS hN,
    kerEquiv_3 (addMonoidEndInProof σA n) (1 - σA) (addMonoidEndInProof addMonoidEndInProof_9 n) (1 - addMonoidEndInProof_9) (addMonoidEndInProof σ n) (1 - σ) hN hS⟩

theorem submoduleFieldEquiv {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (addMonoidEndInProof_9 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = addMonoidEndInProof_9 (e a)) :
    Nonempty (submoduleField σA n ≃+ submoduleField addMonoidEndInProof_9 n) ∧ Nonempty (KerRangeCarrier σA n ≃+ KerRangeCarrier addMonoidEndInProof_9 n) := by
  have hN : ∀ a, e (addMonoidEndInProof σA n a) = addMonoidEndInProof addMonoidEndInProof_9 n (e a) :=
    rangeIdentityMapSumEq σA addMonoidEndInProof_9 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - addMonoidEndInProof_9) (e a) :=
    subIdentity_272 σA addMonoidEndInProof_9 e.toAddMonoidHom he
  exact ⟨kerEquiv (1 - σA) (addMonoidEndInProof σA n) (1 - addMonoidEndInProof_9) (addMonoidEndInProof addMonoidEndInProof_9 n) e hS hN,
    kerEquiv (addMonoidEndInProof σA n) (1 - σA) (addMonoidEndInProof addMonoidEndInProof_9 n) (1 - addMonoidEndInProof_9) e hN hS⟩

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
