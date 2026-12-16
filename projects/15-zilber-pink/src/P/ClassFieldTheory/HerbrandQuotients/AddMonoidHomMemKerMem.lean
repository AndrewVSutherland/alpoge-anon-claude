import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.ProdIdentity
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldEquiv
import P.ClassFieldTheory.HerbrandQuotients.PowEqSubmoduleField
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEqN

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

private lemma powIdentity_1044 {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (addMonoidEndInProof_2 π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (addMonoidEndInProof_2 π ^ k) (addMonoidEndInProof_2 π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma powIdentity_458 {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma deductionOfEquivEq {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (addMonoidEndInProof_9 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = addMonoidEndInProof_9 (e a)) :
    (SubmoduleFieldCondition addMonoidEndInProof_9 n → SubmoduleFieldCondition σA n) ∧ cardSubmoduleField σA n = cardSubmoduleField addMonoidEndInProof_9 n := by
  obtain ⟨⟨subalgebraInProof_4⟩, ⟨E1Impl⟩⟩ := DeductionImpl.ArtinReciprocity.AddMonoidEndTheory.submoduleFieldEquiv σA addMonoidEndInProof_9 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ subalgebraInProof_4.toEquiv.symm, Finite.of_equiv _ E1Impl.toEquiv.symm⟩
  · unfold cardSubmoduleField
    rw [Nat.card_congr subalgebraInProof_4.toEquiv, Nat.card_congr E1Impl.toEquiv]

private lemma addMonoidIdentity (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    SubmoduleFieldCondition (addMonoidEndInProof_6 (1 : AddMonoid.End ℤ) d) n ∧
      cardSubmoduleField (addMonoidEndInProof_6 (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨subalgebraInProof_4⟩, ⟨E1Impl⟩⟩ :=
    DeductionImpl.ArtinReciprocity.AddMonoidEndTheory.powEqSubmoduleField (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨pairIdentity, f1⟩, hq⟩ := DeductionImpl.ArtinReciprocity.AddMonoidEndTheory.addMonoidEqN e he
  refine ⟨⟨Finite.of_equiv _ subalgebraInProof_4.toEquiv.symm, Finite.of_equiv _ E1Impl.toEquiv.symm⟩, ?_⟩
  unfold cardSubmoduleField
  rw [Nat.card_congr subalgebraInProof_4.toEquiv, Nat.card_congr E1Impl.toEquiv]
  rw [show ((Nat.card (submoduleField (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (KerRangeCarrier (1 : AddMonoid.End ℤ) e))
    = cardSubmoduleField (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem powEqCard_4 {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (htrans : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    addMonoidEndInProof_2 π ^ n = 1 ∧ SubmoduleFieldCondition (addMonoidEndInProof_2 π) n ∧
      cardSubmoduleField (addMonoidEndInProof_2 π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have hpowImpl : addMonoidEndInProof_2 π ^ n = 1 := by
    ext f x
    rw [powIdentity_1044, hπ]
    rfl
  refine ⟨hpowImpl, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with surjInvHsurj
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with hSpanIdentity
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have hMinimalPeriodDvdIdentity : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have hPowEqIterateMinimalPeriod : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have hmodImpl : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have hSLeUniv : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [powIdentity_458 π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := htrans (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [hmodImpl, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, powIdentity_458 π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := htrans (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [hmodImpl, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => addMonoidEndInProof_6 (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (addMonoidEndInProof_2 π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      addMonoidEndInProof_6 (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, hPowEqIterateMinimalPeriod]
      rfl
  obtain ⟨hProdIdentityAddMonoid, hτ⟩ := prodIdentity_75 (fun i => addMonoidEndInProof_6 (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (addMonoidIdentity (p i) n (hp_pos i) hn (hMinimalPeriodDvdIdentity i)).1)
  obtain ⟨hback, heq⟩ := deductionOfEquivEq (addMonoidEndInProof_2 π) τ n E hE
  refine ⟨hback hProdIdentityAddMonoid, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(addMonoidIdentity (p i) n (hp_pos i) hn (hMinimalPeriodDvdIdentity i)).2, hSLeUniv]

theorem addMonoidHomMemKerMem {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ addSubgroupInProof_24 X, addMonoidEndInProof_2 π f ∈ addSubgroupInProof_24 X := by
  intro f hf
  rw [addSubgroupInProof_24, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
