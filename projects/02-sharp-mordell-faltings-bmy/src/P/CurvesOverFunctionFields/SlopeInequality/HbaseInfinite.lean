import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem hbaseInfinite : InterCondition_5 := by
  intro cl hK k F _ _ _ _ X A B M hCoeffEqMulPos hbase hdegImpl f hf
  have hinf : Infinite k := by
    have := (‹IrreducibleSubmoduleCondition k F›).charZeroInProof
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (PlaceImpl k F) := cl.ratFunc_8 k F
  obtain ⟨P0⟩ : Nonempty (PlaceImpl k F) := inferInstance
  obtain ⟨s, hOneLeSM, hs0, -⟩ := hbase P0
  have hsA := hCoeffEqMulPos hOneLeSM
  have hPullIdentity_4 : {P : PlaceImpl k F | P.valuationIdentity s + A P ≠ 0}.Finite := by
    refine ((cl.ratFunc_4 k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (PlaceImpl k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (pImpl k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, hOneLeSM⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, hOneLeSM⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', hHbase_4, hFinitePlaceIdentity_2, hByIdentity_273⟩ := hbase P
      have hmem : (⟨s', hHbase_4⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ pImpl k (A - Finsupp.single P 1) at hmem
      rw [cl.placeCondition] at hmem
      have h1 := (P.valuationIdentityIff hFinitePlaceIdentity_2).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (hPullIdentity_4.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (hPullIdentity_4.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have ht0Impl : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := hCoeffEqMulPos t.2
  have hPrimrecIdentity : ∀ P : PlaceImpl k F, P.valuationIdentity s + A P = 0 ∨ P.valuationIdentity (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.valuationIdentity s + A P = 0
    · exact Or.inl hP
    right
    have hAddLeZ : P ∈ hPullIdentity_4.toFinset := hPullIdentity_4.mem_toFinset.2 hP
    have hn : (t : F) ∉ pImpl k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hAddLeZ)) hmem
    rw [cl.placeCondition] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have hEquivEqMul := htA
    rw [cl.placeCondition] at hEquivEqMul
    have hQP : Q = P := by
      by_contra hNeInProof
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm hNeInProof] using hEquivEqMul Q
    subst hQP
    have h1 := (Q.valuationIdentityIff ht0Impl).1 (hEquivEqMul Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : EqnLocallyOpensToBaseData k F) Q) ≤ Q.valuationIdentity (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := cl.ratFunc_56 k F A B s t hsA htA hs0 ht0Impl hPrimrecIdentity hdegImpl f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hOneLeSM hu) (Submodule.mul_mem_mul t.2 hvImpl)

end Arithmetic.FunctionFieldCurves.SlopeInequality
