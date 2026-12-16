import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.MulIdentity
import P.ClassFieldTheory.HerbrandQuotients.OneIdentity
import P.ClassFieldTheory.HerbrandQuotients.ExistsSubmoduleFieldExact
import P.ClassFieldTheory.HerbrandQuotients.RangeOfSurjective

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private lemma cardIff_8 (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem iffComapAddMonoid (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (addMonoidEndInProof_10 : AddMonoid.End H) (quotientAddGroup : ∀ h : H, (addMonoidEndInProof_10 h : A) = σ h) :
    (SubmoduleFieldCondition addMonoidEndInProof_10 n ↔ SubmoduleFieldCondition σ n) ∧ cardSubmoduleField addMonoidEndInProof_10 n = cardSubmoduleField σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (addMonoidEndInProof_10 ⟨x, hx⟩).2
    rw [quotientAddGroup] at this
    exact this
  let addMonoidEndInProof_12 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have hQuotientAddGroupIdentity : ∀ a : A, addMonoidEndInProof_12 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have hSemiconjQuotientAddGroup : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ addMonoidEndInProof_12 :=
    fun a => (hQuotientAddGroupIdentity a).symm
  have hSemiconjSubtype : Function.Semiconj (Subtype.val : H → A) addMonoidEndInProof_10 σ := fun h => quotientAddGroup h
  have hQ : addMonoidEndInProof_12 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(addMonoidEndInProof_12 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (hSemiconjQuotientAddGroup.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have hHn : addMonoidEndInProof_10 ^ n = 1 := by
    ext h
    show ((⇑(addMonoidEndInProof_10 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (hSemiconjSubtype.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have hexact : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (addMonoidEndInProof_10 a) = σ (H.subtype a) := fun a => quotientAddGroup a
  have finiteIndexInProof_21 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = addMonoidEndInProof_12 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨hFiniteOfEncardLeCoeIdentity, hQq⟩ := oneIdentity_73 addMonoidEndInProof_12 n hQ
  obtain ⟨hAevalGtElim, hQ1Impl⟩ := hFiniteOfEncardLeCoeIdentity
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    existsSubmoduleFieldExact addMonoidEndInProof_10 σ addMonoidEndInProof_12 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hexact hfσ finiteIndexInProof_21 hHn hσ hQ
  have ex := mulIdentity_185 addMonoidEndInProof_10 σ addMonoidEndInProof_12 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj hexact hfσ finiteIndexInProof_21
    hHn hσ hQ
  have i0 : Finite (submoduleField addMonoidEndInProof_10 n) ↔ Finite (submoduleField σ n) := by
    constructor
    · intro h
      exact rangeOfSurjective f₀ f₁ e₀
    · intro h
      exact rangeOfSurjective f₅ f₀ e₅
  have i1Impl : Finite (KerRangeCarrier addMonoidEndInProof_10 n) ↔ Finite (KerRangeCarrier σ n) := by
    constructor
    · intro h
      exact rangeOfSurjective f₃ f₄ e₃
    · intro h
      exact rangeOfSurjective f₂ f₃ e₂
  have iff : SubmoduleFieldCondition addMonoidEndInProof_10 n ↔ SubmoduleFieldCondition σ n := by
    unfold SubmoduleFieldCondition
    rw [i0, i1Impl]
  refine ⟨iff, ?_⟩
  by_cases hfin : SubmoduleFieldCondition addMonoidEndInProof_10 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨hAevalGtElim, hQ1Impl⟩
    rw [heq, hQq, mul_one]
  · have hfin' : ¬ SubmoduleFieldCondition σ n := fun h => hfin (iff.mpr h)
    unfold SubmoduleFieldCondition at hfin hfin'
    unfold cardSubmoduleField
    by_cases h0 : Finite (submoduleField addMonoidEndInProof_10 n)
    · have h1 : ¬ Finite (KerRangeCarrier addMonoidEndInProof_10 n) := fun h => hfin ⟨h0, h⟩
      have h1Impl : ¬ Finite (KerRangeCarrier σ n) := fun h => h1 (i1Impl.mpr h)
      rw [(cardIff_8 _).mpr h1, (cardIff_8 _).mpr h1Impl]
      simp
    · have h0Impl : ¬ Finite (submoduleField σ n) := fun h => h0 (i0.mpr h)
      rw [(cardIff_8 _).mpr h0, (cardIff_8 _).mpr h0Impl]
      simp

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
