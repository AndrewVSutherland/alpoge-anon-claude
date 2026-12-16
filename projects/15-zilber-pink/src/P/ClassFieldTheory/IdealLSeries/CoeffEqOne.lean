import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace NumberFieldToFunIdealModulusData

variable {K : Type*} [Field K] [NumberField K]

private lemma coeffEqIdeal (c : NumberFieldToFunIdealModulusData K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold NumberFieldToFunIdealModulusData.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma cardEqIdeal (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem ackMembershipEqCard (n : ℕ) :
    (ackMembership K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeffEqIdeal, cardEqIdeal]
  simp [NumberFieldToFunIdealModulusData.ackMembership]

theorem ackMembershipEqDedekindZeta (s : ℂ) : (ackMembership K).lSeriesCoeff s = dedekindZeta K s := by
  simp only [NumberFieldToFunIdealModulusData.lSeriesCoeff, dedekindZeta]
  congr 1
  funext n
  exact ackMembershipEqCard n

theorem ackMembershipEqGamma (s : ℂ) :
    (ackMembership K).gammaNrRealPlaces s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [NumberFieldToFunIdealModulusData.gammaNrRealPlaces, NumberFieldToFunIdealModulusData.ackMembership]

theorem ackMembership_4 : (ackMembership K).CharZeroSchemeCondition := fun _ _ _ => rfl

theorem coeffLeCard_2 (c : NumberFieldToFunIdealModulusData K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeffEqIdeal, cardEqIdeal]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem coeffEqOne_6 (c : NumberFieldToFunIdealModulusData K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end NumberFieldToFunIdealModulusData

end DeductionImpl
