module

public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.RpowAddRpowNonneg

@[expose] public section

noncomputable section

namespace ArtinLSeries

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem hconjElimNode (hq : ArtinLSeriesCondition_7) (hh : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) : QuantitativeCondition_3 L := by
  intro w₀ β₀ hβ₀ hLe_68
  obtain ⟨ϖ, hgen, hconj, elimNode⟩ := GaloisConjugateShifts.appIdentity_2 (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ hLe_68
  obtain ⟨c₁', C', hMaxEqLeTrans_3, hB⟩ := GaloisConjugateShifts.sqrtBound_18 w₀ ϖ hβ₀ hLe_68 hc₁ C
  refine ⟨c₁', C', hMaxEqLeTrans_3, fun ϑ δ hValuePos_4 hδ A => ?_⟩
  set expAevalIdentity : ℝ := max A 0 with hLamMembership
  have hA0Impl : 0 ≤ expAevalIdentity := le_max_right _ _
  obtain ⟨matrixLog_16, hMulEqMulLeMulOfNonnegRight_6, hB1⟩ := hB ϑ hValuePos_4 δ hδ
  obtain ⟨h₀', hHnpos_5, hQ1Impl⟩ := hQ ϑ matrixLog_16 hValuePos_4 hMulEqMulLeMulOfNonnegRight_6 (3 * expAevalIdentity + 12)
  refine ⟨max h₀' (2 * expAevalIdentity + 8), lt_max_of_lt_left hHnpos_5, fun a => ?_⟩
  obtain ⟨aQ, countableAlgebraicNumbers, hQ2Impl⟩ := hQ1Impl a
  obtain ⟨scInProof_10, hB2⟩ := hB1 expAevalIdentity a aQ hA0Impl
  obtain ⟨c₀, hMaxInProof_5, hc₀, hR1⟩ := GaloisConjugateShifts.logLeSc w₀ hgen hconj elimNode hβ₀ hLe_68 expAevalIdentity a aQ scInProof_10 hA0Impl
  obtain ⟨a', x₂, frameInProof_3⟩ := hB2 c₀ hMaxInProof_5
  obtain ⟨c, hBoundedDegreeIdentity_3, hR2Impl⟩ := hR1 countableAlgebraicNumbers
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, hPowBound_80⟩ := hQ2Impl B
  obtain ⟨x₁, hR3⟩ := hR2Impl B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη existsCongr n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hPowEqSmulPow : η ≤ x ^ (-h₀') :=
    le_trans existsCongr (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have algebraMapInProof_165 : η ≤ x ^ (-(2 * expAevalIdentity + 8)) :=
    le_trans existsCongr (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have hPowIdentity_886 : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 hValuePos_4.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, hIcoInclusion, hENNRealGt, scInProof_7⟩ := hPowBound_80 x hxQ η hη hPowEqSmulPow n hn hPowIdentity_886
  obtain ⟨⟨hK1, hbasisInl, depInProof_135, hHbasisInl_2, hHbasisInl, hNormGt⟩, hfin⟩ :=
    frameInProof_3 x hx₂ η hη algebraMapInProof_165 n hn1 hn hn' N M f hN hM hsize hIcoInclusion hENNRealGt
  refine ⟨GaloisConjugateShifts.cardInProof_47 N n M (GaloisConjugateShifts.galInProof_2 expAevalIdentity x), GaloisConjugateShifts.cardInProof_42 N n M (GaloisConjugateShifts.galInProof_2 expAevalIdentity x),
    GaloisConjugateShifts.cardInProof_44 (n := n) (M := M) f (GaloisConjugateShifts.galInProof_2 expAevalIdentity x),
    GaloisConjugateShifts.cardInProof_46 (n := n) (M := M) f (GaloisConjugateShifts.galInProof_2 expAevalIdentity x) η x, hK1, hbasisInl, depInProof_135, hHbasisInl_2, hHbasisInl, hNormGt, ?_⟩
  intro w hw sc h realInProof_158 τ q _ hq1Impl hq2Impl J
  obtain ⟨G, m, ν, sc', hnz, pNat_3, hCoeffEqBy, hPowEqPowLePowRight_9, hScIdentity_4, hn'', hT', heImpl, hτ', hScHn_3, hScHn_2, hScHn_4, hScHn, ⟨hjj_2⟩,
    extInProof_16, realInProof_32, hMulLeSub, hnx, zMod_272⟩ :=
    hR3 x hx₁ η hη algebraMapInProof_165 n hn1 hn' N M f hN hM hsize hIcoInclusion w hw sc h realInProof_158 q hq1Impl hq2Impl
  haveI := hnz
  have hh1Impl : 1 ≤ h := pNat_3.subInProof.2.2.2.2.2.2.1
  obtain ⟨⟨hSubMemPow, hValueNonneg_127, hQMembership_2, he, hbasisApply, realInProof_112⟩, hMap_2, hmapSpan, frameCondition_2⟩ :=
    hfin h hh1Impl hPowEqPowLePowRight_9 q (GaloisConjugateShifts.artinLSeries_42 q (GaloisConjugateShifts.galInProof_2 expAevalIdentity x) (x ^ c₀) m) hq1Impl hq2Impl hScHn_2 hScHn ν realInProof_32 hMulLeSub τ
  have hP := scInProof_7 (GaloisConjugateShifts.artinLSeries_42 q (GaloisConjugateShifts.galInProof_2 expAevalIdentity x) (x ^ c₀) m) hScHn_2 hScHn_4 w.derivationInProof sc' h hScHn_3
  have mulEqZero_2 : (0 : ℝ) ≤ x ^ (-(3 * expAevalIdentity + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := GaloisConjugateShifts.uniformMordellCountSharpEqRoot w sc h f q (GaloisConjugateShifts.galInProof_2 expAevalIdentity x) w₀ ϖ pNat_3 τ hN hM hn1 extInProof_16 mulEqZero_2 hSubMemPow hValueNonneg_127
    (hQMembership_2.trans hCoeffEqBy) realInProof_32 he (hbasisApply.trans hCoeffEqBy) (realInProof_112.trans hCoeffEqBy) zMod_272 sc' hScIdentity_4 hn'' hT' heImpl hτ' hP ⟨hjj_2⟩ x hnx J
  exact GaloisConjugateShifts.SubmoduleExpIdentityCondition_2.mono hW hMap_2 hmapSpan
    (frameCondition_2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end ArtinLSeries
