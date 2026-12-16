import P.ArithmeticMiyaokaYau.FunctionDegrees.ArithmeticEffectiveFormCondition

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxDefZifyTheory
open FunctionFieldCurves
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuationEqWithZero (P : PlaceImpl k K) : P.valuationIdentity (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold PlaceImpl.valuationIdentity PlaceImpl.sSupIsLocalRing
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem valueEqZero_985 : FunctionFieldCurves.evalLePow k (0 : K) = 0 := by
  have h : (Function.support fun P : PlaceImpl k K => P.valuationIdentity (0 : K)) = ∅ := by
    ext P; simp [valuationEqWithZero]
  unfold FunctionFieldCurves.evalLePow EqnLocallyOpensToBaseData.wittVector_11
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [valuationEqWithZero]

theorem maxIdentity_59 (D : EqnLocallyOpensToBaseData k K) (s : Finset (PlaceImpl k K)) (hs : D.support ⊆ s) :
    D.sumMax = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem finsuppIdentity_4 (D : EqnLocallyOpensToBaseData k K) (s : Finset (PlaceImpl k K)) (hs : D.support ⊆ s) :
    D.asIdealEqP = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem sumMaxNonneg (D : EqnLocallyOpensToBaseData k K) : 0 ≤ D.sumMax := by
  rw [maxIdentity_59 D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem toNatEqSumMax (f : K) : (toNatInProof k f : ℤ) = (FunctionFieldCurves.evalLePow k f).sumMax :=
  Int.toNat_of_nonneg (sumMaxNonneg _)

theorem toNatEqZero : toNatInProof k (0 : K) = 0 := by
  unfold toNatInProof
  rw [valueEqZero_985]
  simp [EqnLocallyOpensToBaseData.sumMax]

variable [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem valuationIdentityIdentity_4 {f : K} (hf : f ≠ 0) (P : PlaceImpl k K) : FunctionFieldCurves.evalLePow k f P = P.valuationIdentity f := by
  have h : (Function.support fun P : PlaceImpl k K => P.valuationIdentity f).Finite := L.ratFunc_4 k K f hf
  unfold FunctionFieldCurves.evalLePow EqnLocallyOpensToBaseData.wittVector_11
  rw [dif_pos h]
  rfl

theorem primeFactorsIff {f : K} (hf : f ≠ 0) {P : PlaceImpl k K} (h : P.valuationIdentity f ≠ 0) :
    P ∈ (FunctionFieldCurves.evalLePow k f).support := by
  rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 L hf]; exact h

theorem toNatEqMax {f : K} (hf : f ≠ 0) (s : Finset (PlaceImpl k K))
    (hs : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s) :
    (toNatInProof k f : ℤ) = ∑ P ∈ s, max 0 (-P.valuationIdentity f) := by
  rw [toNatEqSumMax, maxIdentity_59 _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [valuationIdentityIdentity_4 L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 L hf] at hP
    exact hs P hP

theorem maxIdentity_47 {f : K} (hf : f ≠ 0) (s : Finset (PlaceImpl k K))
    (hs : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.valuationIdentity f) = ∑ P ∈ s, max 0 (-P.valuationIdentity f) := by
  have h0 : (FunctionFieldCurves.evalLePow k f).asIdealEqP = 0 := L.arithmeticCondition_2 k K f hf
  rw [finsuppIdentity_4 _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, valuationIdentityIdentity_4 L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, FunctionFieldCurves.evalLePow k f P = ∑ P ∈ s, (max 0 (P.valuationIdentity f) - max 0 (-P.valuationIdentity f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [valuationIdentityIdentity_4 L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem orderIdentity {f : K} (hf : f ≠ 0) (P : PlaceImpl k K) : P.valuationIdentity f⁻¹ = -P.valuationIdentity f := by
  have h := L.unfoldVAdd k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.valuationIdentity (1 : K) = 0 := by
    have := L.ratFunc k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end Arithmetic.EffectiveFormImpl.MaxDefZifyTheory
