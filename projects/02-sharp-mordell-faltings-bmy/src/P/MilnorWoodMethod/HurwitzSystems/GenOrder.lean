import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

section
variable {d : ℕ}

private def replicateFlatten (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma replicateFlatten_2 {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    KillingFormToSubmoduleCondition (replicateFlatten p q k) ∧ KillingFormToSubmoduleCondition (q :: replicateFlatten p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : replicateFlatten p q (k + 1) = p :: q :: replicateFlatten p q k := by
      simp [replicateFlatten, List.replicate_succ]
    have h1 : KillingFormToSubmoduleCondition (p :: q :: replicateFlatten p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma replicateFlattenEqGen (p q : Fin d) (k : ℕ) :
    matrixNeNatAbs (replicateFlatten p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [replicateFlatten, matrixNeNatAbs]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [replicateFlatten, matrixNeNatAbs, List.replicate_succ, mul_assoc]

private lemma notIsOfFinOrderGen (hnfImpl : MvPolynomialHouseExpHouseData) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, hk1Impl⟩
  have hl := (hnfImpl d 1).unique ⟨(replicateFlatten_2 h k).1, (replicateFlattenEqGen p q k).trans hk1Impl⟩
    ⟨List.IsChain.nil, by simp [matrixNeNatAbs]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [replicateFlatten, List.replicate_succ] at hl

end

theorem genOrder : CMFieldPropertiesCondition_8 := by
  intro uniformMordellCountSharpEqRoot d V _ _ ε S v p hp q hq hpq hεp hAlgebraMapBound_10 hclImpl
  have W := uniformMordellCountSharpEqRoot.arithmeticCondition_4 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → subalgebraMatrixInl ε v (gen i) = v ∧ endInProof_2 ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [TranspositionSystems.matrixGeneralLinearGroup]
  set x : Order.DualNumberInProof (d + 2) := gen p * gen q with hx
  have hxv : subalgebraMatrixInl ε v x = v ∧ endInProof_2 ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q hAlgebraMapBound_10).1, (hgen q hAlgebraMapBound_10).2]
    exact ⟨rfl, rfl⟩
  have hpowImpl : ∀ k : ℕ, subalgebraMatrixInl ε v (x ^ k) = v ∧ endInProof_2 ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ intermediateFieldGt S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := hclImpl
  have aevalInProof_81 : subalgebraMatrixInl ε v (cardLeAdd S ^ N) = v := by
    rw [← (W.2.2.2.2 (cardLeAdd S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.DualNumberInProof (d + 2) := fun n => endInProof_2 ε v (cardLeAdd S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (cardLeAdd S ^ N)).1 _).2, hN1, aevalInProof_81, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬subalgebraMvPolynomial ε S v (x ^ k) := fun hoff =>
      ((uniformMordellCountSharpEqRoot.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [subalgebraMvPolynomial, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (hpowImpl k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (notIsOfFinOrderGen uniformMordellCountSharpEqRoot.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
