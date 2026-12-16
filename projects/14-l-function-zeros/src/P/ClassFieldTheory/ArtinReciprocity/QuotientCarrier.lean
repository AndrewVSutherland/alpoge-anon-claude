import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.RelNormSpanSingletonMulSpanSingleton

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def submonoidIdeal : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => mulNeIsCoprime ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact idealNeIsCoprime m

def conSubmonoidIdeal : Con (submonoidIdeal K m) where
  r I J := IdealIsCoprimeCondition K M m I.1 J.1
  iseqv := ⟨fun I => topNeBotIdeal I.1, fun h => relNormInProof h,
    fun h₁ h₂ => heMulNeZero h₁ h₂⟩
  mul' := fun h h' => heMulNeZero_2 h h'

abbrev QuotientCarrier : Type := (conSubmonoidIdeal K M m).Quotient

variable {K M m}

def quotientCarrier_3 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : QuotientCarrier K M m :=
  (conSubmonoidIdeal K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem cardIdentity_23 : Nat.card (QuotientCarrier K M m) = cardQuotInProof K M m := by
  unfold cardQuotInProof
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem isCancelMulQuotientCarrier : IsCancelMul (QuotientCarrier K M m) := by
  have hl : ∀ a b c : QuotientCarrier K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : IdealIsCoprimeCondition K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact mulAssocMulRightCancel x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem quotientCarrier_5 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    quotientCarrier_3 (M := M) hI = quotientCarrier_3 hJImpl ↔ IdealIsCoprimeCondition K M m I J := by
  exact (conSubmonoidIdeal K M m).eq

theorem quotientCarrier_4 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    quotientCarrier_3 (M := M) (mulNeIsCoprime hI hJImpl) = quotientCarrier_3 hI * quotientCarrier_3 hJImpl := by
  unfold quotientCarrier_3
  rw [← map_mul]
  rfl

theorem quotientCarrier_2 : quotientCarrier_3 (M := M) (idealNeIsCoprime m) = 1 := by
  unfold quotientCarrier_3
  rw [← map_one ((conSubmonoidIdeal K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem quotientCarrierEqX (x : QuotientCarrier K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), quotientCarrier_3 hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
