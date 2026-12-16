module

public import P.EntropyEstimates.ScaleWindowEstimates.LogCondition
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroBound
public import P.EntropyEstimates.ScaleWindowEstimates.ZModGtAdd2
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog9
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeLog2
public import P.EntropyEstimates.ScaleWindowEstimates.ActFam2
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.EntropyEstimates.ScaleWindowEstimates.MatrixLeLog
public import P.EntropyEstimates.ScaleWindowEstimates.LogLeNeZero
public import P.EntropyEstimates.ScaleWindowEstimates.SubmoduleBound
public import P.EntropyEstimates.ScaleWindowEstimates.MulLeSubring
public import P.GaloisPrimeEstimates.ArithmeticDegree.Quantitative2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem computableGtFilter (hH : NeZeroMeasurableConditionCondition) (hR : PrimesCardCondition) : LogCondition_11 := by
  obtain ⟨hFilter_8, hsh⟩ := matrixLeLog_5
  obtain ⟨C1, c1, h1⟩ := neZeroBound_2
  obtain ⟨logHeightDistinct, ofNatCond, h4⟩ := zModGtAdd_2 hH hR
  obtain ⟨matrixLeSubmodule, ofNatCond_2, h5⟩ := neZeroLeLog_6 hH
  obtain ⟨xMemCard, dvdRflMk, h7⟩ := neZeroLeLog_17 hH
  obtain ⟨addSubgroupLam, cn, hn⟩ := submoduleBound_63
  obtain ⟨Cb, hb⟩ := mulLeSubring_7
  obtain ⟨PosLinMonLinData, isAdicCompleteIdeal, hq⟩ := logLeNeZero hH (ofNatCond_2 + dvdRflMk)
  refine ⟨hFilter_8 + C1 + logHeightDistinct + matrixLeSubmodule + xMemCard + addSubgroupLam + Cb + PosLinMonLinData + 1, c1 + ofNatCond + ofNatCond_2 + dvdRflMk + cn + isAdicCompleteIdeal, ?_⟩
  generalize hCdef : hFilter_8 + C1 + logHeightDistinct + matrixLeSubmodule + xMemCard + addSubgroupLam + Cb + PosLinMonLinData + 1 = C
  generalize hCEqAdd : c1 + ofNatCond + ofNatCond_2 + dvdRflMk + cn + isAdicCompleteIdeal = c
  intro w sc g hAddLeFoldl hbig hΛ hEnvIdentity ε Θ r κ hε hLe_85 hη hκ hrn realInProof_61 hLe_51 hLe_78 rpowNonneg_5 hLe_50 realInProof_72 hPowLeT ϖ i₀ kl hMap
    existsDenCast hAddBound_23 hϖ hLogIdentity_7 hKlEqLog N inlInr hN hLogBound_64 m hm1 hMLeR_2
  have hE : padicAlgCl c sc g := ⟨hAddLeFoldl, hbig, hΛ, hEnvIdentity⟩
  have hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap :=
    ⟨hε, hLe_85, hη, hκ, hrn, hm1, hMLeR_2, realInProof_61, hLe_51, hLe_78, rpowNonneg_5, hLe_50, realInProof_72, hPowLeT, existsDenCast, hAddBound_23, hϖ, hLogIdentity_7, hKlEqLog, hN,
      hLogBound_64⟩
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hOneStrictBound_3 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hMLeR_2) realInProof_61
  obtain ⟨E, hAevalDistinct_2, hinj, hEb, hToRingEquivEqBy, hByIdentity_283, hLogLePow_15, hreg⟩ :=
    hsh C (by omega) Θ κ m N hOneStrictBound_3 hm1 hLe_50 realInProof_72 hLe_51 hMBound_6 hLogBound_64
  refine ⟨matrixInProof_253 E, hAevalDistinct_2, hinj, hToRingEquivEqBy, fun R hR1 hR2Impl => ?_⟩
  have hCastSuccIdentity_2 : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (powBoundInProof_232 ϖ hOneStrictBound_2 ha) hR1
  have e5 : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have hSBound_4 := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) E hreg
    hEb hinj _ hToRingEquivEqBy hLogLePow_15 R (hCastSuccIdentity_2 (by omega)) hR2Impl
  rw [e5] at hSBound_4
  refine ⟨hSBound_4.1, ?_⟩
  intro N₁ hProdNeZeroIffDistinct_2 hN₁ hN₁' hNeZeroMeasurableCondition ζ hζ
  obtain ⟨Q, hAevalGtElim, hQ1Impl, hQ2Impl, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap
    (hS.mono (by omega) (by omega)) hNeZeroMeasurableCondition _ hByIdentity_283 hLogLePow_15
  have hLeTransIdentity_66 : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have hPowBound_156 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ ofNatCond_2 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (powBoundInProof_505 sc hLeTransIdentity_66 (by omega)) hQ1Impl
  have hPowBound_152 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ dvdRflMk ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (powBoundInProof_505 sc hLeTransIdentity_66 (by omega)) hQ1Impl
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => hQ2Impl
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    (matrixInProof_253 E) hinj _ hToRingEquivEqBy hLogLePow_15 R (hCastSuccIdentity_2 (by omega)) hR2Impl N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap
    (hS.mono (by omega) (by omega)) (matrixInProof_253 E) hinj _ hToRingEquivEqBy hLogLePow_15 (fun _ => Q) hPowBound_156 hQl J
  have hDistGtInl := d2 N₁ hN₁ (le_trans (powBoundInProof_261 sc hε (by omega) (by omega)) hN₁') hNeZeroMeasurableCondition ζ hζ
  have phiInProof_2 := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    (matrixInProof_253 E) hinj _ hToRingEquivEqBy hLogLePow_15 hLeTransIdentity_66 (fun _ => Q) hPowBound_152 hQl J hNeZeroMeasurableCondition R (hCastSuccIdentity_2 (by omega)) hR2Impl
  obtain ⟨hDerivativeLeMul, hnuImpl⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap
    (hS.mono (by omega) (by omega)) (matrixInProof_253 E) hinj _ hToRingEquivEqBy hLogLePow_15 R (hCastSuccIdentity_2 (by omega)) hR2Impl
  have hPowIdentity_203 := analyticAtBound sc 5
  have hAlgebraMapEqHd := d1
  have hLamIdentity_49 := Le.lamInProof_2 hDistGtInl hPowIdentity_203
  have hDistEqBy_13 := d3.trans hPowIdentity_203
  have hsup := actFam (zMod_15 (𝓔 := matrixInProof_253 E) (N₁ := N₁)) (mulNotMemNonunits (w := w) (matrixInProof_253 E) N ϖ R)
    (arithmeticSearchHeights (N := N) (Q := fun _ => Q) (matrixInProof_253 E) fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
    (5 * m : ℝ≥0)
    (specCommRingCat_9 := 5 * κ * (subringInProof_13 m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * ResidueFamilyEstimates.oneInProof sc 6) hAlgebraMapEqHd hLamIdentity_49 hDistEqBy_13 (fun X hX => by
      have a := hSBound_4.2 X hX
      have b := phiInProof_2 X hX
      ring_nf at a b hPowIdentity_203 ⊢
      linarith)
  have hSumMemPowerset := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (ResidueFamilyEstimates.oneInProof sc 6)
    (FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) (matrixInProof_253 E) N ϖ R)) hε hLe_85 hκ hm1 hMLeR_2 (by norm_num) (valueNonneg_13 sc 6)
    (oneBound_59 sc 6) hDerivativeLeMul (by rw [mul_comm]; exact hnuImpl)
  exact ⟨hsup.1, fun A X modInProof => (hsup.2 A X modInProof).trans hSumMemPowerset⟩

theorem filter' (hH : NeZeroMeasurableConditionCondition) : LogCondition_11 :=
  computableGtFilter hH (quantitativeInProof_9 hH)

end ArtinLSeries.Filter
