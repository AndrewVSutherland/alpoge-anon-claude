import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem modelSkel : GenConditionCondition_3 := by
  intro T hV hJImpl L _ S γ n hB hn
  have hC := T.evalEqPow.aevalEqAlgebraMap
  obtain ⟨hd, -, hgen, hfarImpl, hPar_8, hsecImpl, -⟩ := T.evalEqPow.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => hsecImpl n 0 y (fun _ _ => rfl)
  have hGenDistinct_2 : ∀ β ∈ S.topIdentity, ∃ y ∈ S.mvPowerSeries_2 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have hPowBound_87 : β ∈ S.rangeBound := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (hPar_8 hB β hPowBound_87).2 hβ
    obtain ⟨-, hNeInProof, -⟩ := hfarImpl β hPowBound_87 h2
    obtain ⟨y, hy, hvImpl⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using hNeInProof) (by omega)
    exact ⟨y, hy, by rw [hvImpl β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have hGenDistinct : ∀ β ∈ S.rangeBound, ∃ y ∈ S.mvPowerSeries_2 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact hGenDistinct_2 β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have hopImpl : S.topInProof β ∈ S.topIdentity :=
        Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, hvImpl⟩ := hGenDistinct_2 _ hopImpl
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hvImpl
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.endInProof) ∈ S.rangeBound
  · exact hGenDistinct _ hγ
  by_cases hpos : 0 < S.d j
  · exact (hJImpl L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : genusImpl L (S.K j) = 0 := (hB.1 j).2 h0
  have hvalImpl : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp hvalImpl
  obtain ⟨hSumMemRange, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, hvImpl⟩ := hGenDistinct _ hSumMemRange
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply hvImpl
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.iffAlgebraMap hC (P.inlInProof_5 0)).mpr (P.inlInProof_5 1)
  have hR := (hC.placeCondition L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : EqnLocallyOpensToBaseData L (S.K i) := evalLePow L (y i) + (n • (S.X i).K + n • S.wittVectorRangeBound i) with hD
  have polynomialInProof_117 : ∀ R : PlaceImpl L (S.K i), D R = R.valuationIdentity (y i) + (n * (S.X i).K R + n * S.wittVectorRangeBound i R) := by
    intro R
    simp [hD, valuationIdentityIdentity_4 hC.ratFunc_4 hy0]
  have hLogIdentity_31 : ∀ R : PlaceImpl L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.valuationIdentityIff hy0).mp (hR R)
    simp at this
    rw [polynomialInProof_117]
    linarith
  have hNatDegreeIdentity_6 : D.asIdealEqP = 0 := by
    rw [hD, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree,
      hC.arithmeticCondition_2 L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.wittVectorRangeBound i).asIdealEqP := rfl
    rw [EqnLocallyOpensToBaseData.mLeAdd] at this
    rw [← mul_add, ← this, h0]
    ring
  have hQMembership_2 : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum at hNatDegreeIdentity_6
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => hLogIdentity_31 R).mp hNatDegreeIdentity_6 Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, evalEvalInProof_15⟩ := hgen ⟨i, Q⟩
  have hGenNeMulNeZero : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have hordImpl : Q.valuationIdentity (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.unfoldVAdd L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.valuationIdentityIdentity hC.unfoldVAdd hg0]
    change Q.valuationIdentity (y i) + n * Q.valuationIdentity (S.gen ⟨i, Q⟩) = 0
    rw [evalEvalInProof_15]
    rw [polynomialInProof_117] at hQMembership_2
    change Q.valuationIdentity (y i) + n * ((S.X i).K Q + S.wittVectorRangeBound i Q) = 0
    linarith
  exact (Q.valuationIdentityIff_2 hC hGenNeMulNeZero ((Q.valuationIdentityIff hGenNeMulNeZero).mpr hordImpl.ge)).mpr hordImpl

end Arithmetic.Parshin.Loc
