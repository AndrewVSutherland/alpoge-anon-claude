import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.ToFunArithmeticFunction

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem notDFunLikeNeIff (hm : m ≠ ⊥) [Finite (QuotientCarrier K M m)] (χ : QuotientCarrier K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (toFunArithmeticFunction hm χ).CharZeroSchemeCondition := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := quotientCarrierEqX x
  have h := hP I hI.1 hI.2
  change arithmeticFunction χ I = 1 at h
  rw [arithmeticFunction, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem quotientCarrierEqIsCoprime (hm : m ≠ ⊥) [Finite (QuotientCarrier K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : QuotientCarrier K M m →* ℂˣ, (toFunArithmeticFunction hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (QuotientCarrier K M m) : ℂ) else 0 := by
  have := isCancelMulQuotientCarrier K M m
  have hpowImpl : ∀ (χ : QuotientCarrier K M m →* ℂˣ) (n : ℕ),
      arithmeticFunction χ (v.asIdeal ^ n) = arithmeticFunction χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, arithmeticFunctionEqOne]
    | succ n ih => rw [pow_succ, arithmeticFunctionIdentity, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have hvImpl : v.asIdeal ≠ ⊥ := v.ne_bot
    have zMod_270 : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at hvImpl ⊢
      exact pow_ne_zero k hvImpl
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨zMod_270, hc.pow_left⟩
    have hs : ∀ χ : QuotientCarrier K M m →* ℂˣ,
        (toFunArithmeticFunction hm χ).toFun v.asIdeal ^ k = (χ (quotientCarrier_3 h) : ℂ) := by
      intro χ
      change arithmeticFunction χ v.asIdeal ^ k = _
      rw [← hpowImpl, arithmeticFunction, dif_pos h]
    rw [finsum_congr hs, sumEqCard_9]
    have hiff : quotientCarrier_3 (M := M) h = 1 ↔ IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤ := by
      rw [← quotientCarrier_2 (M := M) (m := m), quotientCarrier_5]
    by_cases hr : IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : QuotientCarrier K M m →* ℂˣ, (toFunArithmeticFunction hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change arithmeticFunction χ v.asIdeal ^ k = 0
      rw [(arithmeticFunctionIffIsCoprime χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
