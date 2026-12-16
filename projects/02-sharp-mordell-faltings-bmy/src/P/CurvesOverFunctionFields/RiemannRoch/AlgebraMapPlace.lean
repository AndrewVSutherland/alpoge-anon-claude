import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)

private theorem existsAlgebraMap_8 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {a : F} (ha : P.oneLeFinrank 0 a) (s : Multiset k)
    (h : P.oneLeFinrank 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.oneLeFinrank 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.valuationIdentityIffExp hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.oneLeFinrank 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', hHr_7, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have hordImpl : P.valuationIdentity (a - algebraMap k F r) = 0 := by
        have h1 : P.oneLeFinrank 0 (a - algebraMap k F r) := P.subEqAddNeg hM hA ha (P.algebraMapInProof_4 hC r)
        rw [P.valuationIdentityIff h0] at h1
        have h2 : ¬ (1 ≤ P.valuationIdentity (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, hordImpl, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem hHr_7, hr'⟩

private theorem existsAlgebraMap_2 (hN : AlgebraMapTranscendentalCondition) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hR : PlaceCondition_3) {a : F} (ha : P.oneLeFinrank 0 a) : ∃ c : k, P.oneLeFinrank 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : IrreducibleSubmoduleCondition k F).isAlgClosedInProof
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra hallImpl
    push Not at hallImpl
    exact P.ne_top (eq_top_iff.mpr fun x _ => hallImpl x)
  have hb0Impl : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have hAddEqBy_10 : P.valuationIdentity b < 0 := by
    have h1 : ¬ P.oneLeFinrank 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.valuationIdentityIff hb0Impl] at h1
    omega
  set t := b⁻¹ with ht
  have ht0Impl : t ≠ 0 := inv_ne_zero hb0Impl
  have hValuationIdentityEqBy_8 : 1 ≤ P.valuationIdentity t := by
    rw [P.orderIdentity hM hb0Impl]
    omega
  have htbImpl : t * b = 1 := inv_mul_cancel₀ hb0Impl
  let S := Algebra.adjoin k ({a} : Set F)
  let LieRangeCondition : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.hAlgebraMapMemR }
  have hSR : S ≤ LieRangeCondition := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have hSge : ∀ s : S, P.oneLeFinrank 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have hIsAlgebraicIdentity_30 : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := hIsAlgebraicIdentity_30
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have hkeyImpl : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have htermImpl : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have hinImpl : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hinImpl]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [htbImpl, one_pow, mul_one]
    rw [Finset.sum_congr rfl htermImpl] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [htbImpl, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.oneLeFinrank 1 (p.leadingCoeff : F) := by
    rw [hkeyImpl]
    refine P.unfoldMapNeg hM (P.sumMembership hA _ 1 _ fun i hi => ?_)
    have hinImpl : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.oneLeFinrank 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.orderIdentity_3 hM ht0Impl]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast hinImpl
      nlinarith
    simpa using P.algebraMapInProof_3 hM (hSge (p.coeff i)) htp
  have hLeadingCoeffEqBy : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := hLeadingCoeffEqBy
  have hLeadingCoeffNeLeadingCoeffNeZero : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hLeadingCoeffNeLeadingCoeffNeZero (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hprodImpl : P.oneLeFinrank 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.oneLeFinrank 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.valuationIdentityIdentity_7 hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := existsAlgebraMap_8 P hM hA hC ha _ hprodImpl
  exact ⟨r, hr⟩

theorem algebraMapPlace : PlaceConditionCondition_19 := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.oneLeFinrank 1 (a - algebraMap k F c) := existsAlgebraMap_2 P hN hM hA hC hR ha
  simp only [PlaceImpl.val, h, dite_true]
  exact Classical.choose_spec h

end Arithmetic.FunctionFieldCurves
