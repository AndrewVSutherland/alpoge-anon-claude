import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

namespace PlaceValuationIdentityCondition_8

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F)
include hC

theorem valueEqZero_2 : P.val (0 : F) = 0 :=
  P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (c := 0) (Or.inl (by simp))

theorem valueEqZero_111 (z : F) (j : ℤ) : P.aevalEqZero_4 z j 0 = 0 := by
  have hr : ∀ m, P.polynomialMvPolynomial_17 z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [PlaceImpl.polynomialMvPolynomial_17]
    | succ m ih => simp [PlaceImpl.polynomialMvPolynomial_17, ih, valueEqZero_2 hC P]
  unfold PlaceImpl.aevalEqZero_4
  split_ifs
  · rfl
  · rw [hr, valueEqZero_2 hC P]

theorem inlInr_71 {z g : F} {m : ℤ} (hz : P.valuationIdentity z = 1) (h : ∀ i < m, P.aevalEqZero_4 z i g = 0) : P.oneLeFinrank m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.ratFunc_17 k F P z g hz hg).2 (h _ hlt)

theorem valueEqZero_412 {z g : F} {m i : ℤ} (hz : P.valuationIdentity z = 1) (hg : P.oneLeFinrank m g) (hi : i < m) : P.aevalEqZero_4 z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact valueEqZero_111 hC P z i
  · exact (hC.ratFunc_17 k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.valuationIdentityIff h0).1 hg))

end PlaceValuationIdentityCondition_8

open PlaceValuationIdentityCondition_8 in
theorem derivationValuationIdentity : InterCondition_4 := by
  intro hC k F _ _ _ _ X P z hz
  have subringLeCard : ∀ (d : Derivation ℤ k k) a, RedAlgebraMapMapAlgebraMapOnFunData d a →
      (∀ e ≤ (1 : ℤ), P.oneLeFinrank e (a z) → ∀ n f, P.oneLeFinrank n f → P.oneLeFinrank (n + e - 1) (a f)) ∧
      (P.oneLeFinrank 0 (a z) → ∀ f, P.oneLeFinrank 0 f → P.oneLeFinrank 0 (a f)) ∧
      (a z ≠ 0 → P.valuationIdentity (a z) = 0 → ∀ f, P.valuationIdentity f ≠ 0 → a f ≠ 0 ∧ P.valuationIdentity (a f) = P.valuationIdentity f - 1) := by
    intro d a hl
    have hWittVectorGt := hC.ratFunc_11 k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.oneLeFinrank e (a z) → ∀ n f, P.oneLeFinrank n f → P.oneLeFinrank (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply inlInr_71 hC P hz
      intro i hi
      rw [hWittVectorGt.2 f i, valueEqZero_412 hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases hHouseEqBy : a z = 0
      · rw [hHouseEqBy, valueEqZero_111 hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.valuationIdentityIff hHouseEqBy).1 hae).trans hj.1
        rw [valueEqZero_412 hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := hWittVectorGt.1.2 ((hC.placeCondition_2 k F P _).2 h0)
      exact (hC.placeCondition_2 k F P _).1 (this f ((hC.placeCondition_2 k F P f).2 hf))
    · intro hHouseEqBy hordImpl f hf
      have rEqZero : f ≠ 0 := fun h => hf (by rw [h, P.valuationEqWithZero])
      have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (k := k) (F := F)
      have hc : P.aevalEqZero_4 z (P.valuationIdentity f - 1) (a f) ≠ 0 := by
        rw [hWittVectorGt.2 f (P.valuationIdentity f - 1), valueEqZero_412 hC P hz ((P.valuationIdentityIff rEqZero).2 le_rfl) (by omega), map_zero, zero_add,
          hordImpl, show P.valuationIdentity f - 1 + 1 - P.valuationIdentity f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.valuationIdentity f - 1 - 0 + 1 = P.valuationIdentity f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.ratFunc_17 k F P z (a z) hz hHouseEqBy).2
          rwa [hordImpl] at this
        · exact_mod_cast hf
        · exact (hC.ratFunc_17 k F P z f hz rEqZero).2
      have hNeInProof : a f ≠ 0 := fun h => hc (by rw [h, valueEqZero_111 hC P])
      refine ⟨hNeInProof, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (valueEqZero_412 hC P hz ((P.valuationIdentityIff hNeInProof).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [hordImpl])) (P.valuationIdentity f) f ((P.valuationIdentityIff rEqZero).2 le_rfl)
        have := (P.valuationIdentityIff hNeInProof).1 h1
        omega
  refine ⟨subringLeCard, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with hAddIdentity_8
  have hDz := X.valueNeZero_19 hC.ratFunc hC.frameCondition hC.derivationCondition P hz
  have hOneIdentity_20 : δ z = 1 := by
    rw [hAddIdentity_8, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := subringLeCard 0 _ (derivationRestrictScalars δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have hz0Impl : P.oneLeFinrank 0 (δ z) := by rw [hOneIdentity_20]; exact Or.inr (by rw [P.valuationIdentityIffExp hC.unfoldVAdd])
  have hreg : ∀ (j : ℕ) g, P.oneLeFinrank 0 g → P.oneLeFinrank 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 hz0Impl _ (ih g hg)
  have hdownImpl : ∀ (m : ℤ) g, P.oneLeFinrank m g → P.oneLeFinrank (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) hz0Impl m g hg
  have hexact : ∀ g, P.valuationIdentity g ≠ 0 → δ g ≠ 0 ∧ P.valuationIdentity (δ g) = P.valuationIdentity g - 1 :=
    h3 (by rw [hOneIdentity_20]; exact one_ne_zero) (by rw [hOneIdentity_20, P.valuationIdentityIffExp hC.unfoldVAdd])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have hitImpl : ∀ j : ℕ, P.oneLeFinrank ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hdownImpl _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
    rw [map_zero, sub_zero]
    exact P.leTransInProof (by omega) (hitImpl j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.oneLeFinrank n f := ih f hf (fun j hj => h j (by omega))
      by_cases rEqZero : f = 0
      · exact Or.inl rEqZero
      rw [P.valuationIdentityIff rEqZero] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.valuationIdentity f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hvImpl : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.algebraMapInProof_8 hC.ratFunc_2      hf
        rw [hvImpl, map_zero, sub_zero, P.valuationIdentityIff rEqZero] at this
        omega
      · obtain ⟨hNeInProof, hordImpl⟩ := hexact f (by omega)
        have hSupportHouseEqBy := ih (δ f) (h2 hz0Impl f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.valuationIdentityIff hNeInProof).1 hSupportHouseEqBy
        omega

end Arithmetic.FunctionFieldCurves.SlopeInequality
