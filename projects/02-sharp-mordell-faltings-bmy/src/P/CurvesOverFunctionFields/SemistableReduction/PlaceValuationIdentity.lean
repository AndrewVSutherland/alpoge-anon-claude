import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem sumIdentity_515 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.aevalEqZero_4 z i (∑ j, c j • r j) = ∑ j, c j * P.aevalEqZero_4 z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.ratFunc_30 k F P z hz
  have key : ∀ f, P.aevalEqZero_4 z i f = (φ f).coeff i := by
    intro f
    have hSupportEqIsWF : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.valuationIdentity f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [PlaceImpl.aevalEqZero_4, not_le.mp h])
    simp only [hφ f, PlaceImpl.powerSeriesExpand, hSupportEqIsWF, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem placeValuationIdentity_3 : ArithmeticCondition_162 := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (PlaceImpl k F), ∀ x, x ∈ T ↔ C x ∧ x.valuationIdentity u ≠ 0 :=
    ⟨_, fun x => (valuationIdentityDistinct_5 hC C hu).mem_toFinset⟩
  have hordImpl : ∀ x, C x → 0 ≤ x.valuationIdentity u := fun x hx => (x.valuationIdentityIff hu).1 (hint x hx).1
  have hcountImpl : ∑ x ∈ T, (x.valuationIdentity u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.valuationIdentity u = n :=
      (sumIdentity_37 C (fun x => x.valuationIdentity u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.valuationIdentity u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (hordImpl x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.valuationIdentity u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.aevalEqZero_4 p.1.1.aevalIff_4 (p.1.2 : ℤ) (r j)
      map_add' := by
        intro c c'
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext p
        simp [Finset.mul_sum, mul_assoc] }
  have hdim : finrank k (I → k) < finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_sigma, Fintype.card_fin]
    simp only [Finset.card_range]
    omega
  obtain ⟨c, hcKImpl, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.oneLeFinrank 0 (∑ j, c j • r j) := x.sumMembership hC.addValuationWithTop _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_4 hC.ratFunc (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases hxTImpl : x ∈ T
  · have hz := x.evalIdentity_6 hC.ratFunc_3
    have hcoefImpl : ∀ i : ℕ, i < (x.valuationIdentity u).toNat → x.aevalEqZero_4 x.aevalIff_4 i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨hxTImpl, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hcKImpl]
        rfl
      rw [sumIdentity_515 hC x hz]
      exact h
    have hgn : 0 ≤ x.valuationIdentity (∑ j, c j • r j) := (x.valuationIdentityIff hg).1 hg0
    have hle : x.valuationIdentity u ≤ x.valuationIdentity (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.ratFunc_17 k F x x.aevalIff_4 _ hz hg).2
      have h := hcoefImpl (x.valuationIdentity (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.valuationIdentityIdentity_2 hC.unfoldVAdd hg hu]
    omega
  · have h0 : x.valuationIdentity u = 0 := by
      by_contra h
      exact hxTImpl ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.algebraMapInProof_3 hC.unfoldVAdd hg0 (x.inrOrderIdentity hC hu h0)

end Arithmetic.FunctionFieldCurves.NodalReduction
