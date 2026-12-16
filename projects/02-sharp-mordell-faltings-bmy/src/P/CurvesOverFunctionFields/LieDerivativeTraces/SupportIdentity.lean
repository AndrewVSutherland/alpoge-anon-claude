import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

namespace Arithmetic.FunctionFieldCurves.Height.SingleEqSameCoeAddTheory

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
theorem finsuppEqMul (P : PlaceImpl k F) (n : ℤ) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n) = n := by
  simp [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index]

theorem algebraMapHa (hC : CardInjectiveSupportMonomialPrimes) {E : EqnLocallyOpensToBaseData k F} {f g : F} {P : PlaceImpl k F} (hf : f ∈ pImpl k E)
    (hg : P.valuationIdentity g = E P) : P.oneLeFinrank 0 (f * g) := by
  have h1 := (hC.placeCondition k F E f).mp hf P
  have h2 : P.oneLeFinrank (E P) g := Or.inr hg.ge
  have := P.algebraMapInProof_3 hC.unfoldVAdd h1 h2
  rwa [neg_add_cancel] at this

theorem cMemAsIdeal (hC : CardInjectiveSupportMonomialPrimes) (E : EqnLocallyOpensToBaseData k F) (hg : genusImpl k F = 0) (hE : E.asIdealEqP = 0) :
    ∃ s ∈ pImpl k E, s ≠ 0 ∧ ∀ P : PlaceImpl k F, P.valuationIdentity s = -E P := by
  have h1 := hC.ratFunc_10 k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have hNeInProof : pImpl k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.arithmeticCondition_5 k F (E - Finsupp.single P 1) (by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hE, finsuppEqMul]; norm_num)
  have hsP : s ∉ pImpl k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.placeCondition] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.valuationIdentityIff hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.valuationIdentity s) := fun h => hQ ((Q.valuationIdentityIff hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem existsValuationIdentitySupport (hC : CardInjectiveSupportMonomialPrimes) (E B : EqnLocallyOpensToBaseData k F) (hB : ∀ P ∈ B.support, B P = 1)
    (hdegImpl : 2 * (genusImpl k F : ℤ) ≤ (E - B).asIdealEqP + 1) (P : PlaceImpl k F) (hP : P ∈ B.support) :
    ∃ f ∈ pImpl k E, f ≠ 0 ∧ P.valuationIdentity f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.oneLeFinrank (-(E Q) + 1) f := by
  have hnb := hC.ratFunc_14 k F (E - B + Finsupp.single P 1) P (by rw [EqnLocallyOpensToBaseData.mLeAdd, finsuppEqMul]; exact hdegImpl)
  rw [add_sub_cancel_right] at hnb
  have hle : pImpl k (E - B) ≤ pImpl k (E - B + Finsupp.single P 1) :=
    withZeroExpLeExpLe hC.placeCondition (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : pImpl k (E - B) < pImpl k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have rEqZero : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have castInProof_95 := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.placeCondition] at hf hf'
  push Not at hf'
  obtain ⟨LatticeSubmoduleCondition, hAevalGtElim⟩ := hf'
  have hHf : LatticeSubmoduleCondition = P := by
    by_contra hNeInProof
    exact hAevalGtElim (by simpa [Finsupp.single_apply, Ne.symm hNeInProof] using hf LatticeSubmoduleCondition)
  subst hHf
  have a := (LatticeSubmoduleCondition.valuationIdentityIff rEqZero).mp (hf LatticeSubmoduleCondition)
  have b : ¬ (-(E LatticeSubmoduleCondition - B LatticeSubmoduleCondition) ≤ LatticeSubmoduleCondition.valuationIdentity f) := fun h => hAevalGtElim ((LatticeSubmoduleCondition.valuationIdentityIff rEqZero).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, castInProof_95] at a b
  refine ⟨f, ?_, rEqZero, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.placeCondition]
    intro Q
    refine Q.leTransInProof ?_ (hf Q)
    by_cases hQP : Q = LatticeSubmoduleCondition
    · subst hQP; simp [castInProof_95]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.leTransInProof (by omega) h

theorem valueEqZero_2 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) : P.val (0 : F) = 0 := by
  simpa using P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (0 : k)

theorem supportIdentity_27 (hC : CardInjectiveSupportMonomialPrimes) (E B : EqnLocallyOpensToBaseData k F) (hB : ∀ P ∈ B.support, B P = 1)
    (hdegImpl : 2 * (genusImpl k F : ℤ) ≤ (E - B).asIdealEqP + 1) (g : PlaceImpl k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.valuationIdentity (g P) = E P) (c : PlaceImpl k F → k) :
    ∃ f ∈ pImpl k E, ∀ P ∈ B.support, P.oneLeFinrank 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ pImpl k E, f ≠ 0 ∧ P.valuationIdentity f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.oneLeFinrank (-(E Q) + 1) f := fun P hP => existsValuationIdentitySupport hC E B hB hdegImpl P hP
  choose! e he using hb
  have hM := hC.unfoldVAdd
  have hA := hC.addValuationWithTop
  have hunit : ∀ P ∈ B.support, P.valuationIdentity (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have hzeroImpl : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.oneLeFinrank 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.algebraMapInProof_3 hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.oneLeFinrank (E Q) (g Q))
    exact Q.leTransInProof (by omega) this
  set a : PlaceImpl k F → k := fun P => P.val (e P * g P) with mvPowerSeriesSlice
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.valuationIdentityIff_2 hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.oneLeFinrank 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.sumMembership hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.algebraMapInProof_3 hM (Q.algebraMapInProof_4 hC.ratFunc (c P * (a P)⁻¹)) (hzeroImpl P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.algebraMapInProof_3 hM (Q.algebraMapInProof_4 hC.ratFunc (c Q * (a Q)⁻¹))
        (Q.algebraMapInProof_11 hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.aevalEqC hM hA hC.ratFunc hC.ratFunc_2 key⟩
  have h2 := hA k F Q 0 _ _ (Q.leTransInProof (by norm_num) key) (Q.algebraMapInProof_4 hC.ratFunc (c Q))
  rwa [sub_add_cancel] at h2

end Arithmetic.FunctionFieldCurves.Height.SingleEqSameCoeAddTheory
