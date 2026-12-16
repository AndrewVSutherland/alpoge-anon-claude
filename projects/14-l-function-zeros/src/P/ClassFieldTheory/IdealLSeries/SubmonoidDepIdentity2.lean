import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.ArtinReciprocity.GalKeyEq
import P.ClassFieldTheory.IdealLSeries.IdealAlgebraMap
import P.ClassFieldTheory.IdealLSeries.ExistsGal

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma isCoprimeInProof_13 (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra hNeInProof
  exact hm (le_sup_right.trans_eq (hp.eq_of_le hNeInProof le_sup_left).symm)

private lemma toFunIdentity_12 (c e f : NumberFieldToFunIdealModulusData K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.CharZeroSchemeCondition) (p : Ideal (𝓞 K))
    (hpmImpl : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hpmImpl (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (isCoprimeInProof_13 p c.modulus hpmImpl h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (isCoprimeInProof_13 p f.modulus hpmImpl h2)
  have hNeInProof : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact hNeInProof ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem submonoidDepIdentity_3 (hr : NumberFieldIsGaloisCondition) (hhk : NumberFieldDifferentiableCondition)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : NumberFieldToFunIdealModulusData K) (c' : NumberFieldToFunIdealModulusData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → NumberFieldToFunIdealModulusData K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (IicPrimeCardCondition.galInProof hr χ).toFun I) :
    ((IicPrimeCardCondition.submonoidDep K K').filter fun χ ↦ (d χ).CharZeroSchemeCondition).card = if c'.CharZeroSchemeCondition then 1 else 0 := by
  have key : ∀ χ, (d χ).CharZeroSchemeCondition → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (IicPrimeCardCondition.galInProof hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (IicPrimeCardCondition.galInProof hr χ).modulus, ?_, fun p hp hle ↦
      toFunIdentity_12 c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.hModulusNeBot, (IicPrimeCardCondition.galInProof hr χ).hModulusNeBot⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := existsGal hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine galKeyEq hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [IicPrimeCardCondition.submonoidDep], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (idealAlgebraMap hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
