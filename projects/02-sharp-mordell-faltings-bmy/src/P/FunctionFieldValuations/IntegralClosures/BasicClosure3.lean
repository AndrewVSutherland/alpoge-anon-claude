import P.FunctionFieldValuations.IntegralClosures.Clear

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing IsMaxToLocalSubringMemOfIsMaxOfIsTheory MapOneSubOfLtMemMapIffOfSurjectiveTheory

theorem basicClosure_3 (h : ContractData_6) : ValuationSubringDetLogCondition := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, hTraceIdentity_2, hMeasurableIdentity_2, polynomialEqMvPolynomial, el⟩ := transcendentalEqDetLog hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [AnalyticOnNhdSubfieldCondition.detLog, polynomialEqMvPolynomial, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ hTraceIdentity_2
  have isOpenMemTarget := (h.contractInProof K L W hW φ hTraceIdentity_2 U hU).2.2.2.2.2.2.1 hMeasurableIdentity_2
  obtain ⟨a, ha, va⟩ := genEqAeval hU hφ hMeasurableIdentity_2
  have mem : φ - algebraMap K L a ∈ detLog W φ U := sub_mem (subringLeDetLog_2 hφ subringMembership_8) (algebraMapMemLoc ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => hTraceIdentity_2 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have p3Impl : ∀ V ∈ isReducedCompleteOrthogonal W φ, detLog W φ U ≤ V.V.toSubring → ∃ P, detLog W φ (AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩) = detLog W φ U := by
    intro V rangeIff_2 le
    obtain ⟨_, -⟩ := hV V
    let ρ : detLog W φ U →+* V.AlgebraicClosureMvPolynomialCarrier := (residue V.V).comp ((detLog W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.polynomialIdentity y := fun y => (V.polynomialIdentityEqResidue_3 (le y.2)).symm
    let I : Ideal (detLog W φ U) := (maximalIdeal U).comap ((detLog W φ U).subtype.codRestrict U fun y => logHeightLeFinrank_4 hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := valuationIdentity_17 ρ I fun y hy e => by
      obtain ⟨n, i⟩ := subNeDetLog y.2 ((hI y).1 hy)
      refine V.polynomialIdentityIffValuation_2.2 (valuationEqOne n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.redIdentity V.V.one_mem (le y.2), V.redEqOne, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := coeffIdentity_11 (k := ResidueField W) O (fun e => by
      have := (valuationIff_30 _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.aevalAevalEqZero (le mem), e] at this
      exact this.elim (rangeIff_2.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.polynomialIdentityEqAlgebraMap]
      exact hρ ⟨_, algebraMapMemLoc c.2⟩ ▸ (hO _).1
    obtain ⟨differentiableOnIdentity, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((valuationStrictBound_7 hU differentiableOnIdentity).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have primrecGtPair : ∀ Q : valuationSubringInProof K L, (∀ x ∈ detLog W φ U, Q.1 x ≤ 1) → detLog W φ (bijectiveKer W Q) = detLog W φ U := by
    intro Q le
    obtain ⟨differentiableOnIdentity, hr⟩ := hQ Q
    have lt : ∀ x ∈ detLog W φ U, U.valuation x < 1 → (bijectiveKer W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (valuationIff_30 _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := subNeDetLog (mul_mem (algebraMapMemLoc ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.specMapIdentity (le x hx))
    refine ((valuationStrictBound_7 hU differentiableOnIdentity).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := isOpenMemTarget x hx
    simpa using (bijectiveKer W Q).add_mem _ _ (((bijectiveKer W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (algebraMapMemLoc hc)) l).le) ((differentiableOnIdentity c).2 hc)
  have hB : ∀ V ∈ isReducedCompleteOrthogonal W φ, subringInProof_23 W.toSubring φ ≤ V.V.toSubring := fun V rangeIff_2 => subringLeToSubring V.above rangeIff_2.1
  refine ⟨?_, ?_, p3Impl, primrecGtPair⟩
  · by_contra! c
    choose! t mvPowerSeries_4 ht using fun V (rangeIff_2 : V ∈ isReducedCompleteOrthogonal W φ) => finitePlaceEqAlgebraMap hφ (hB V rangeIff_2)
      fun le => (p3Impl V rangeIff_2 le).elim fun P => c ⟨V, P⟩ rangeIff_2
    have modularFormEta : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V rangeIff_2 => mvPowerSeries_4 V (fin.mem_toFinset.1 rangeIff_2)
    obtain ⟨e, e0, ⟨V, rangeIff_2, ev⟩, he⟩ := evalIff fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using modularFormEta.2) fun V => (hV V).2.1 _
    have := subringLeToSubring hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (subringBound_5 le_top modularFormEta.1) (algebraMapMemSubring_2 trivial), he⟩)
    refine ((valuationIff_23 U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [modularFormEta.2, valuationIff_14 hU, ← valuationIff_14 V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 rangeIff_2), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V rangeIff_2)
    exact prod_mem fun V' m' => hB V rangeIff_2 (mvPowerSeries_4 V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, modularFormEta, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (primrecGtPair Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := subringLeToSubring hU hφ ((cl _).2 ⟨hs, fun V rangeIff_2 => (valuationIff_23 _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V rangeIff_2 modularFormEta.1)).trans (rangeIff_2.2 a))⟩)
    exact ((valuationIff_23 U a0).1 this).not_gt (modularFormEta.2 ▸ va)

end Arithmetic.FunctionFieldValuations
