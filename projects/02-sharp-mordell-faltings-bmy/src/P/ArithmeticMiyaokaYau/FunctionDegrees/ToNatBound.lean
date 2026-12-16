import P.ArithmeticMiyaokaYau.FunctionDegrees.MaxBound

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
open FunctionFieldCurves MaxDefZifyTheory
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem maxLeGenus (X : Frame k K) (s : Finset (PlaceImpl k K)) (hs1 : X.K.support ⊆ s)
    (hs2Impl : ∀ P : PlaceImpl k K, P.valuationIdentity X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (genusImpl k K : ℤ) - 2 + 2 * toNatInProof k X.x := by
  have hdegImpl : X.K.asIdealEqP = 2 * (genusImpl k K : ℤ) - 2 := L.ratFunc_7 k K X
  rw [finsuppIdentity_4 X.K s hs1] at hdegImpl
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * toNatInProof k X.x := by
    rw [toNatEqMax L (valueNeZero_67 X) s hs2Impl, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (valuationIdentityStrictBound L X P).1
  linarith

theorem ncardLeGenus (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * genusImpl k K + 4 * toNatInProof k X.x := by
  let s := X.K.support ∪ (FunctionFieldCurves.evalLePow k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have hs2Impl : ∀ P : PlaceImpl k K, P.valuationIdentity X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (primeFactorsIff L (valueNeZero_67 X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.valuationIdentity X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.valuationIdentity X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (valuationIdentityStrictBound L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← toNatEqMax L (valueNeZero_67 X) s hs2Impl] at hc
  have := maxLeGenus L X s hs1 hs2Impl
  have hp : (0 : ℤ) ≤ toNatInProof k X.x := by positivity
  zify; linarith

theorem toNatLeGenus (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, toNatInProof k φ ≤ w * (2 * genusImpl k K + 2 * toNatInProof k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, toNatEqZero]; exact Nat.zero_le _
  have hφ' : φ ∈ pImpl k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : PlaceImpl k K, P.oneLeFinrank (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.placeCondition k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (FunctionFieldCurves.evalLePow k X.x).support ∪ (FunctionFieldCurves.evalLePow k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hs2Impl : ∀ P : PlaceImpl k K, P.valuationIdentity X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (primeFactorsIff L (valueNeZero_67 X) h))
  have hEquivIdentity : ∀ P : PlaceImpl k K, P.valuationIdentity φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (primeFactorsIff L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := maxLeGenus L X s hs1 hs2Impl
  zify
  rw [toNatEqMax L h0 s hEquivIdentity]
  calc ∑ P ∈ s, max 0 (-P.valuationIdentity φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (genusImpl k K : ℤ) + 2 * toNatInProof k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem toNatBound_2 (X : Frame k K) (f : K) :
    toNatInProof k (X.D f) ≤ 2 * toNatInProof k f + 2 * genusImpl k K + 2 * toNatInProof k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, toNatEqZero]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, toNatEqZero]; exact Nat.zero_le _
  let s := X.K.support ∪ (FunctionFieldCurves.evalLePow k X.x).support ∪ (FunctionFieldCurves.evalLePow k f).support ∪
    (FunctionFieldCurves.evalLePow k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hs2Impl : ∀ P : PlaceImpl k K, P.valuationIdentity X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (primeFactorsIff L (valueNeZero_67 X) h)))
  have hEquivIdentity : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (primeFactorsIff L hf h))
  have hSBound_4 : ∀ P : PlaceImpl k K, P.valuationIdentity (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (primeFactorsIff L hD h)
  zify
  rw [toNatEqMax L hD s hSBound_4]
  have h1 : ∑ P ∈ s, max 0 (-P.valuationIdentity (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.valuationIdentity f)) :=
    Finset.sum_le_sum fun P _ => maxBound_22 L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← toNatEqMax L hf s hEquivIdentity] at h1
  have := maxLeGenus L X s hs1 hs2Impl
  linarith

end Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
