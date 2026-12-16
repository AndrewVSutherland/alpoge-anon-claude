import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma qDvdDifferentIdeal (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal)
    (hI : Q.inertia Gal(M/K) ≠ ⊥) : Q ∣ differentIdeal (𝓞 K) (𝓞 M) := by
  by_contra h
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (not_dvd_differentIdeal_iff (A := 𝓞 K)).1 h
  have he : Q.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  apply hI
  rw [← Subgroup.card_eq_one,
    Ideal.card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K)) Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K)) Q Gal(M/K), he]

theorem finitePlaceIsUnramifiedIn :
    ∃ R : Finset (Ideal (𝓞 K)), ∀ p, p ∈ R ↔ p.IsMaximal ∧ IdealIsMaximalCondition K M p := by
  classical
  have hD : differentIdeal (𝓞 K) (𝓞 M) ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  have hfin : {p : Ideal (𝓞 K) | p.IsMaximal ∧ IdealIsMaximalCondition K M p}.Finite := by
    refine ((Ideal.finite_factors hD).image
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 M) => v.asIdeal.under (𝓞 K))).subset ?_
    rintro p ⟨_, Q, hQ, hQp, hI⟩
    refine ⟨⟨Q, hQ.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)⟩, ?_, hQp⟩
    exact qDvdDifferentIdeal Q hQ hI
  exact ⟨hfin.toFinset, fun p => by simp⟩

theorem oneLeCardIdeal (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    1 ≤ cardIdeal K M p ∧ cardIdeal K M p ≤ Module.finrank K M := by
  classical
  have hsetImpl : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : cardIdeal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [cardIdeal, ← hsetImpl, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum]
  refine ⟨IsDedekindDomain.one_le_primesOver_ncard p (𝓞 M), ?_⟩
  obtain ⟨P, hSubringGtMvPolynomial, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
  have H := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(M/K)) p P
  rw [IsGalois.card_aut_eq_finrank] at H
  rw [← H, mul_assoc]
  refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => ?_)
  rw [mul_assoc, h0, mul_zero] at H
  exact Module.finrank_pos.ne' H.symm

end NormIndex

end ArtinReciprocity

end DeductionImpl
