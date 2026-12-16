import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem specCoordBlowupChartRing : LiftConeConditionCondition := by
  intro G hAnalyticAtLeMax hClosureMembership hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  obtain ⟨-, -, x1, x2Impl⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM β
  have isAdicCompleteSpan := M.algebraMapMembership_3 hC hV β (b.algebraMapLeOne_2 (β.2.val y))
  suffices h : ∃ a ∈ M.idealMvPowerSeries β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.rangeBound → M.v (S.topInProof β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 isAdicCompleteSpan, ?_, fun hβ => ?_⟩
    · rw [hV.polynomialIdentityIdentity_2 _ _ _ a1.2.1 isAdicCompleteSpan.2.1, a2, hV.polynomialIdentityEqAlgebraMap, sub_add_cancel]
    · rw [hV.polynomialIdentityIdentity_2 _ _ _ a1.2.2 isAdicCompleteSpan.2.2, (hV.polynomialIdentityEqZero _ _ a1.2.2).mpr (a3 hβ), hV.polynomialIdentityEqAlgebraMap, zero_add]
  have h1 := β.2.algebraMapInProof_11 hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | y0Impl
  · exact ⟨0, (M.ring hC β).zero_mem, hV.redEqZero _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.hRedEqY β.1 y'
  have f1 := (hV.redIff hf).mpr y0Impl
  obtain ⟨e, k, m, u, he, -, hm, hu, singleIdentity, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (hClosureMembership L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have tendstoGtAtTop := (hV.redIff x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.polynomialIdentityIdentity _ _ _ h1.le h3.le, h2, h4, zpow_add₀ tendstoGtAtTop]⟩) ⟨map_one _, 0, by rw [hV.redEqOne, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.redIdentity_6 (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, primrecGtUnpair⟩ := hu.2 β (.inl rfl)
  have commuteIdentity : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [singleIdentity, hV.mulIdentity_27, map_mul, map_mul, commuteIdentity, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.mulLeOne (commuteIdentity k).le p1.le
    rw [singleIdentity, Algebra.smul_def, Algebra.smul_def, hV.polynomialIdentityIdentity _ _ _ h0.le (hV.mulLeOne h2 u1.le),
      hV.polynomialIdentityIdentity _ _ _ h0.le (hV.mulLeOne (commuteIdentity _).le u1.le), hV.polynomialIdentityIdentity _ _ _ h2 u1.le,
      hV.polynomialIdentityIdentity _ _ _ (commuteIdentity _).le u1.le, hV.polynomialIdentityIdentity _ _ _ (commuteIdentity k).le p1.le, p2, hV.redIdentity_6 x1, hV.redIdentity_6 x1,
      zpow_add₀ tendstoGtAtTop]
  obtain ⟨l, analyticAtInProof, -, hl⟩ := hV.lNeAlgebraMap_2 (G.spanRange_3.mean L Ω t hB) be (hV.mulLeOne (commuteIdentity (k + j)).le u1.le)
  have h2 := h1.resolve_left y0Impl
  rw [e1, hl, β.2.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc analyticAtInProof, hV.polynomialIdentityIdentity _ _ _ (commuteIdentity _).le u1.le, hV.redIdentity_6 x1,
    hC.unfoldVAdd _ _ _ _ _ (zpow_ne_zero _ tendstoGtAtTop) (β.2.aNeZero_3 hC primrecGtUnpair), β.2.valuationIdentityIdentity hC.unfoldVAdd tendstoGtAtTop,
    (hM.par β).2.1, β.2.valuationIdentityEqZero_2 hC primrecGtUnpair] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.algebraMapMembership_3 hC hV β be.le)
      ((M.ring hC β).mul_mem (M.powMembership_21 hC β (hM.par β).1 n) hu.genMembership_2)
  · rw [hV.mulIdentity_27, be, map_mul, hu.topEqOne_3, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (iffUnfoldNegPos ((map_ne_zero (M.v (S.topInProof β).1)).mpr fun h => by simp [h] at x1)).mp (x2Impl hβ).1

end Arithmetic.FunctionFieldCurves.LocalImpl
