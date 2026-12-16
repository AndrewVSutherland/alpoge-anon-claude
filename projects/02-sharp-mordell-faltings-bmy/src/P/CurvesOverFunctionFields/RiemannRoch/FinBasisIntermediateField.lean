import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem maxIdentity_119 (hZImpl : PlaceValuationIdentityCondition_6) {y : F} (hy : y ≠ 0) (P : PlaceImpl k F) :
    mapRangeMax k y P = max 0 (-(P.valuationIdentity y)) := by
  unfold mapRangeMax
  refine EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ ((hZImpl k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [IrreducibleSubmoduleCondition k F] in
private theorem linearIndependentGtPow_7 {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem finBasisIntermediateField : PlaceConditionFinrankCondition_3 := by
  intro hN hI hF hS hM _ _ _ hZImpl _ k F _ _ _ _ x hx
  obtain ⟨htrImpl, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : EqnLocallyOpensToBaseData k F := ∑ i, mapRangeMax k (u i : F)
  have scaleInProof_5 : ∀ (P : PlaceImpl k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.valuationIdentity (u i))) ≤ C P := by
    intro P i
    rw [← maxIdentity_119 hZImpl (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => mapRangeMax k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [maxIdentity_119 hZImpl (hu0 i') P]
    exact le_max_left _ _
  have hC0Impl : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [maxIdentity_119 hZImpl (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (scaleInProof_5 P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.asIdealEqP, fun r => ?_⟩
  set A := (r : ℤ) • mapRangeMax k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ pImpl k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.orderIdentity_3 hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [maxIdentity_119 hZImpl hx0 P]
    have hc := scaleInProof_5 P i
    have hui := le_max_right 0 (-(P.valuationIdentity (u i)))
    rcases le_total 0 (P.valuationIdentity x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := pImpl k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have hpowImpl : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (linearIndependentGtPow_7 htrImpl).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have hprodImpl := linearIndependent_smul hpowImpl u.linearIndependent
  have hvImpl : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert hprodImpl using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := hvImpl.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hstepImpl := hS k F A (A + C) (le_add_of_nonneg_right hC0Impl)
  rw [add_sub_cancel_left] at hstepImpl
  have hcardImpl : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at hcardImpl
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end Arithmetic.FunctionFieldCurves
