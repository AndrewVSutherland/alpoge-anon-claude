import P.CurvesOverFunctionFields.GaussValuations.TaylorEqSub

noncomputable section

namespace Arithmetic.Parshin.Val

namespace ProdFilterMulProdFilterNotMulLtMulTheory

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem maxLeMul_3 (H : ValuationCoeffTaylorData β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) (mvPolynomialEqEval b r) 0 ρ := by
  have hsplit := univIdentity_47 b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set mapSumLt := ∏ j ∈ I, (X - C (b j)) with hQin
  set mapSumLt_3 := ∏ j ∈ O, (X - C (b j)) with mapSumLt_2
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | hIneImpl
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (valueNonneg_104 H _)
  have hmemI : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have hCircleMapDistinct : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 hIneImpl
  have hinImpl : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (hmemI j hj).le, prod_const]
  have hCardIdentity_79 : algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt 0 ρ = ρ ^ I.card := by rw [prodIdentity_31 H b I, hinImpl]
  have hProdIdentity_25 : algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [prodIdentity_31 H b O]
    exact prod_congr rfl fun j hj => max_eq_right (hCircleMapDistinct j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := by
    rw [prodIdentity_31 H b O]
  rw [hinImpl, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ := by
    have h := aevalIdentityLeMax H P (I.card - 1)
    rwa [hP, eraseEqSum b r I hIneImpl] at h
  have hF0 := valueNonneg_104 H (mvPolynomialEqEval b r)
  have hSqrtEqMulNonneg_3 := valueNonneg_104 H mapSumLt_3
  have hP0 := valueNonneg_104 H P
  have hkeyImpl : algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) (mvPolynomialEqEval b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have hR0Impl := valueNonneg_104 H R
    have hPQ : algebraicIndependentIdentity (logHeightLeFinrank_2 β) (P * mapSumLt_3) 0 ρ = algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ :=
      H.mul _ _
    have extInProof_16 : algebraicIndependentIdentity (logHeightLeFinrank_2 β) (R * mapSumLt) 0 ρ = algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, hCardIdentity_79]
    have e1' : P * mapSumLt_3 = mvPolynomialEqEval b r - R * mapSumLt := by rw [hsplit]; ring
    have e2' : R * mapSumLt = mvPolynomialEqEval b r - P * mapSumLt_3 := by rw [hsplit]; ring
    have h1 := subLeMax_6 H (mvPolynomialEqEval b r) (R * mapSumLt)
    rw [← e1', hPQ, extInProof_16] at h1
    have h2 := subLeMax_6 H (mvPolynomialEqEval b r) (P * mapSumLt_3)
    rw [← e2', hPQ, extInProof_16, max_eq_right hlt.le] at h2
    have hCardEqH2 :
        algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ * ρ ^ I.card ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := h2
    have hCardEqBy_116 :
        algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have hprodImpl : 0 < algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := lt_of_le_of_lt hF0 hlt
    have emptyInProof_10 : 0 < algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ = 0 := le_antisymm h hR0Impl
      rw [h0, zero_mul] at hCardEqBy_116
      linarith
    have errInProof_16 : 0 < algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at hprodImpl
      exact lt_irrefl _ hprodImpl
    have setInProof_4 : 0 < algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ = 0 := le_antisymm h hSqrtEqMulNonneg_3
      rw [h0, mul_zero] at hprodImpl
      exact lt_irrefl _ hprodImpl
    have hex := mvPolynomialEqCoeff_7 H P
    set j0Impl := Nat.find hex with findInProof_9
    have hj0 : (β (P.coeff j0Impl) : ℝ) * ρ ^ j0Impl = algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ := Nat.find_spec hex
    have hminImpl : ∀ i < j0Impl, (β (P.coeff i) : ℝ) * ρ ^ i < algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (aevalIdentityLeMax H P i) (Nat.find_min hex hi)
    have hRangeEqBy_12 : j0Impl < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff j0Impl = 0 := eraseEqZero b r I j0Impl h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (mvPolynomialEqEval b r).coeff j0Impl = P.coeff j0Impl * mapSumLt_3.coeff 0 +
        ((∑ x ∈ (antidiagonal j0Impl).erase (j0Impl, 0), P.coeff x.1 * mapSumLt_3.coeff x.2) +
          (R * mapSumLt).coeff j0Impl) := by
      rw [hsplit, coeff_add, coeff_mul P mapSumLt_3,
        ← add_sum_erase _ _ (show (j0Impl, 0) ∈ antidiagonal j0Impl from mem_antidiagonal.2 (add_zero j0Impl))]
      ring
    have hInlEqRename : 0 < ρ ^ j0Impl := pow_pos hρ _
    have hc1 : (β (P.coeff j0Impl * mapSumLt_3.coeff 0) : ℝ) * ρ ^ j0Impl =
        algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := by
      rw [map_mul, NNReal.coe_mul, mapSumLt_2, coeffIdentity_53, ← hProdIdentity_25, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ j0Impl < algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ →
        β y < β (P.coeff j0Impl * mapSumLt_3.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy hInlEqRename.le
    have hMulPosIdentity_3 : 0 < β (P.coeff j0Impl * mapSumLt_3.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff j0Impl * mapSumLt_3.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff j0Impl * mapSumLt_3.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal j0Impl).erase (j0Impl, 0), P.coeff x.1 * mapSumLt_3.coeff x.2) <
        β (P.coeff j0Impl * mapSumLt_3.coeff 0) := by
      apply Valuation.map_sum_lt' _ hMulPosIdentity_3
      intro x hx
      apply hbound
      obtain ⟨hNeInProof, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < j0Impl := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at hNeInProof hsum ⊢
        omega
      have e : ρ ^ j0Impl = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := hminImpl x.1 hx1
      have h2 := aevalIdentityLeMax H mapSumLt_3 x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (mapSumLt_3.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (mapSumLt_3.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := mul_lt_mul_of_pos_right h1 setInProof_4
    have hB : β ((R * mapSumLt).coeff j0Impl) < β (P.coeff j0Impl * mapSumLt_3.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ hMulPosIdentity_3
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ j0Impl = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := aevalIdentityLeMax H R x.1
      have h2 : (β (mapSumLt.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        coeffLtCard H hρ b I hmemI x.2 hx2
      have hn : 0 ≤ (β (mapSumLt.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (mapSumLt.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (mapSumLt.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ * ((β (mapSumLt.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < algebraicIndependentIdentity (logHeightLeFinrank_2 β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 emptyInProof_10
        _ ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) P 0 ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ := hCardEqH2
    have hfr : β ((mvPolynomialEqEval b r).coeff j0Impl) = β (P.coeff j0Impl * mapSumLt_3.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := aevalIdentityLeMax H (mvPolynomialEqEval b r) j0Impl
    rw [hfr, hc1] at hlast
    linarith
  have hpowImpl : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpowImpl]
  have hS' := mul_le_mul_of_nonneg_right hS hSqrtEqMulNonneg_3
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [hkeyImpl])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * algebraicIndependentIdentity (logHeightLeFinrank_2 β) mapSumLt_3 0 ρ) := by ring
    _ ≤ ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) (mvPolynomialEqEval b r) 0 ρ := hk'

end ProdFilterMulProdFilterNotMulLtMulTheory

open ProdFilterMulProdFilterNotMulLtMulTheory in
theorem keyProdCongr : ValuationConditionCondition_12 := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := maxLeMul_3 H0 hρ (fun i => b i - c) r
  rw [taylorIdentity_2 Hc H0, taylorEqSub]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end Arithmetic.Parshin.Val
