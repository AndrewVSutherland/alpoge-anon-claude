module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog3
public import P.EntropyEstimates.ShiftedEntropyInequality.ScIdentity
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeSc
public import P.EntropyEstimates.ShiftedEntropyInequality.PowBound
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_17 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 → 0 ≤ qInProof →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    (∀ (α : matrixInProof_2 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q₀ (icoIndicator_2 g i₀ kl hMap α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : MixedSampleSpace → CoeffEvalCondition 𝓔 N, IsUniformLocal X →
      5 * κ * (subringInProof_13 m : ℝ) * (gam - ε) - ResidueFamilyEstimates.oneInProof sc 6 ≤
        conePairing ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) ((arithmeticSearchHeights 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) := by
  obtain ⟨Co, co, ho⟩ := scIdentity_4 hH
  obtain ⟨CastCharZeroIntegerData, toExtInProof_22, hw⟩ := neZeroLeSc_4 hH
  obtain ⟨evalNeEvalEval, dvdRflAlg, h6Impl⟩ := neZeroLeLog_8 hH
  obtain ⟨cs, hs⟩ := powBoundInProof_253 (evalNeEvalEval + Co) Co
  obtain ⟨Ci, ci, hi⟩ := neZeroLeSc_5 hH (co + toExtInProof_22 + dvdRflAlg)
  refine ⟨Co + CastCharZeroIntegerData + evalNeEvalEval + Ci, co + toExtInProof_22 + dvdRflAlg + ci + cs, ?_⟩
  generalize hCdef : Co + CastCharZeroIntegerData + evalNeEvalEval + Ci = C
  generalize hCEqAdd : co + toExtInProof_22 + dvdRflAlg + ci + cs = c
  intro w sc g hE ε Θ r κ m N inlInr ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 hLeTransIdentity_66 Q hAevalGtElim hQ1Impl hQ2Impl J hNeZeroMeasurableCondition R hR1 hR2Impl
    X hX
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have logInProof_149 := hE.oneLeMul
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hE.logBound.2.2.2.1
  have hPowBound_72 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
  obtain ⟨R', sc', Q', hPolynomialIdentity_5, hPowEqLeCeil, hHRIdentity, hEImpl, hω, hT, hG, hn, dirInProof_10, hAevalIdentityHymem, hPowEqLeCeil_9, inlInrSc, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) hNeZeroMeasurableCondition qInProof hLogLePow_15
  have hfo : UnivFilterCondition_2 ((g.β * sc.T) ^ co) Q' := dirInProof_10.mono (pow_le_pow_right₀ logInProof_149 (by omega))
  have hfw : UnivFilterCondition_2 ((g.β * sc.T) ^ toExtInProof_22) Q' := dirInProof_10.mono (pow_le_pow_right₀ logInProof_149 (by omega))
  have hPowEqMono_4 : UnivFilterCondition_2 ((g.β * sc.T) ^ dvdRflAlg) Q' := dirInProof_10.mono (pow_le_pow_right₀ logInProof_149 (by omega))
  obtain ⟨hle, hLtOfLtOfLeIdentity_8, hnuImpl⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap
    (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 R
    (le_trans (powBoundInProof_232 ϖ hOneStrictBound_2 (by omega)) hR1) hR2Impl R' hPowEqLeCeil hHRIdentity sc' (hEImpl.mono (by omega)) hω hT hG hn Q'
    hfo inlInrSc (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 (by omega)) hLeTransIdentity_66) (hAevalIdentityHymem i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) R'
    hPowEqLeCeil hHRIdentity sc' (hEImpl.mono (by omega)) hω hT hG hn Q' hfw inlInrSc K J' B hB
  have hMonoIdentity_22 := h6Impl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj
    qInProof hToRingEquivEqBy hLogLePow_15 Q (fun i => le_trans (powBoundInProof_505 sc hLeTransIdentity_66 (by omega)) (hQ1Impl i)) hQ2Impl J Q'
    (fun i => le_trans (powBoundInProof_505 sc hLeTransIdentity_66 (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hPowBound_72 _) hLeTransIdentity_66) (hAevalIdentityHymem i))) inlInrSc hPowEqMono_4 J' _ _ _ hle X B hX hB
  have hslImpl := subringBound_18 ε κ m hS.ε_pos hS.cardDepLe hS.hPowIdentity hS.hOneLeM
  have hsmImpl := hs sc Θ hS.leTransLe (le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_7)
  have he0 := valueNonneg_13 sc 5
  have hValueNonneg_40 := valueNonneg_13 sc 6
  have e1 := mul_le_mul_of_nonneg_left hLtOfLtOfLeIdentity_8 he0
  have e2 := mul_le_mul_of_nonneg_left hnuImpl he0
  ring_nf at hMonoIdentity_22 hwit hslImpl hsmImpl e1 e2 ⊢
  linarith

end ArtinLSeries.Filter
