module
public import P.SmallPlaneModels.FunctionFieldReduction.QIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.TranscendentalTranscendental

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

variable {sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition}

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
private theorem withZeroIdentity_17 {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
private theorem powLeWithZero {P : valuationSubringInProof k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (OfSubmoduleQuotientExpEqOneTheory.valuationLtOne_8.1 ha) n

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
private theorem mapDomainEqSupport (D : Dv k L) (Q : valuationSubringInProof cardFactorial FrameCondition) [DecidableEq (valuationSubringInProof cardFactorial FrameCondition)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem mapDomainMembership (hg : genusImpl k L = genusImpl cardFactorial FrameCondition) (hspImpl : ∀ Q : valuationSubringInProof cardFactorial FrameCondition, ∃ t : L,
      R.MemTranscendentalTranscendentalData t ∧ Q.1 (R.existsPresheafStalk t) ≤ 1 ∧ ∀ P, R.CondSuccCondition t P Q → sp P = Q)
    {D : Dv k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ pImpl D) : R.existsPresheafStalk f ∈ pImpl (D.mapDomain sp) := by
  classical
  by_cases hfW : f ∈ R.W
  swap
  · rw [valueEqZero_116 hfW]
    exact zero_mem _
  refine withZeroIff.2 fun Q => ?_
  obtain ⟨t, ht, hQ, valuationAlgebraMap_5⟩ := hspImpl Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ subalgebraInProof_27 k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.existsPresheafStalk a ≠ 0 ∧
      Q.valuationIdentity (R.existsPresheafStalk a) = if R.CondSuccCondition t P Q then 1 else 0 := fun P hP =>
    ht.valuationIdentityDistinct_8 hg (Finset.mem_filter.1 hP).2 hQ
  choose! a haAImpl haW hAsIdealIffValuation ha0 fixInProof_2 using hloc
  have hnatImpl : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ subalgebraInProof_27 k t := by
    refine redBound_3.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases hSMembership_7 : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ hSMembership_7]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [hnatImpl] using powLeWithZero (hAsIdealIffValuation P' hSMembership_7) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (redBound_3.1 (haAImpl P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (withZeroIff.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have polynomialInProof_117 : D P' = 0 := by
        by_contra h
        exact hSMembership_7 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [polynomialInProof_117] using withZeroIff.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (redBound_3.1 (haAImpl P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (haW P hP) _
  have hEuclideanDomainIdentity_2 := redBound_3.1 (ht.subalgebraMembership_5 hgA) Q hQ
  rw [huHcardIdentity_2 hfW (prod_mem hpW), prodIdentity_49 hpW, map_mul, map_prod] at hEuclideanDomainIdentity_2
  let c : valuationSubringInProof k L → ℤ := fun P => if R.CondSuccCondition t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.existsPresheafStalk (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [powIdentity_31, map_pow, Q.subtypeIdentity (ha0 P hP), fixInProof_2 P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.CondSuccCondition t P Q
    · simp [c, hN, hnatImpl]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, withZeroIdentity_17, Finset.sum_neg_distrib] at hEuclideanDomainIdentity_2
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [mapDomainEqSupport]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.CondSuccCondition t P Q
          · simp [c, hN, valuationAlgebraMap_5 P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.existsPresheafStalk f)
      = Q.1 (R.existsPresheafStalk f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' hEuclideanDomainIdentity_2 le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem IsSmoothIsSaturatedCondition.swapZeroMem (h : R.IsSmoothIsSaturatedCondition)
    (hspImpl : ∀ D : Dv k L, 0 ≤ D → ∀ f ∈ pImpl D, R.existsPresheafStalk f ∈ pImpl (D.mapDomain sp)) : R.MapDomainCondition sp := by
  intro D f hf
  by_cases hfW : f ∈ R.W
  swap
  · rw [valueEqZero_116 hfW]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.algebraMapInProof_15
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (valuationSubringInProof k L))
  set E : Dv k L := D⁻ + (2 * genusImpl k L) • mvPolynomialEqAeval P₀ with hE
  have hptImpl : 0 ≤ (2 * genusImpl k L) • mvPolynomialEqAeval P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have hE0 : 0 ≤ E := add_nonneg (negPart_nonneg D) hptImpl
  have hFinrankEqBy_6 : 2 * (genusImpl k L : ℤ) ≤ E.degree := by
    have := OfSubmoduleQuotientExpEqOneTheory.degreeNonneg (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ hptImpl
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have hMapDomainEqDegree : (E.mapDomain sp).degree = E.degree := mapDomainEqDegree_2 sp E
  have hres : R.submoduleCardFactorial (pImpl E) = pImpl (E.mapDomain sp) := by
    refine ht.submoduleEqOfLeOfFinrankLeEq (hspImpl E hE0) ?_
    have h1 := canonicalHeightsEqDegree (k := k) (L := L) (D := E) (by omega)
    have h2 := canonicalHeightsEqDegree (k := cardFactorial) (L := FrameCondition) (D := E.mapDomain sp) (by rw [hMapDomainEqDegree, ← h.genusIdentity]; omega)
    rw [← h.genusIdentity, hMapDomainEqDegree] at h2
    unfold canonicalHeights_2 at h1 h2
    omega
  refine withZeroIff.2 fun Q => ?_
  obtain ⟨ub, hubImpl, hRightNeZeroOfMulDistinct_2, hCardFactorialFrameCondition⟩ := fNeValuationIdentity (k := cardFactorial) (L := FrameCondition) (D := E.mapDomain sp)
    (by rw [hMapDomainEqDegree, ← h.genusIdentity]; exact hFinrankEqBy_6) {Q}
  obtain ⟨u, algebraMapRatFunc_6, hElimInrIdentity, rfl⟩ := iffSubmoduleSubsetSpan_2.1 (hres ▸ hubImpl)
  have hfu := hspImpl (D + E) hDE (f * u) (mulMemAdd_2 hf algebraMapRatFunc_6)
  rw [huHcardIdentity_2 hfW hElimInrIdentity, Finsupp.mapDomain_add] at hfu
  have hQ := withZeroIff.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.subtypeIdentity hRightNeZeroOfMulDistinct_2, hCardFactorialFrameCondition Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem IsSmoothIsSaturatedCondition.existsQIdentityGenusIdentity (h : R.IsSmoothIsSaturatedCondition) : ∃ sp, R.MapDomainCondition sp := by
  obtain ⟨sp, hspImpl⟩ := h.qIdentity_13
  exact ⟨sp, h.swapZeroMem fun _ hD _ hf => mapDomainMembership h.genusIdentity hspImpl hD hf⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
