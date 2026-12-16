module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog13
import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog12
import P.EntropyEstimates.ScaleWindowEstimates.SubmoduleMatrixLeSqrt
import P.EntropyEstimates.ScaleWindowEstimates.IndepFunGt
import P.EntropyEstimates.ScaleWindowEstimates.LocZMod
import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroInjective
import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog7
import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog8
import P.EntropyEstimates.ScaleWindowEstimates.AckBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.OneLeRpowHQTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem supportIdentity (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁)), IsUniformLocal (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.firstMoment = 0 → IsFixedByStabilizer X₀ u →
      conePairing ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)) u ≤
        ResidueFamilyEstimates.oneInProof sc 4 * radius u := by
  obtain ⟨CsImpl, cs, hS2⟩ := MulNegOfNegOfPosScTheory.neZeroLeLog_15 hH
  obtain ⟨subringMvPolynomial_2, cf, hMap_2⟩ := BExistsPrimeLtAndLeTwoMulTheory.neZeroLeLog_12 hH
  obtain ⟨subgroupEquiv_3, cm, hM⟩ := MeasureRealIUnionFintypeLeRpowAddTheory.neZeroLeLog_16 hH
  obtain ⟨EncArrTopEncData, ofRealIdentity, hX⟩ := BBijectiveTheory.neZeroLeLog_9 hH
  obtain ⟨ce, hE⟩ := ToNatEqZeroPowRpowInvNatCastTheory.existsNeZeroInjective
  refine ⟨CsImpl + subringMvPolynomial_2 + subgroupEquiv_3 + EncArrTopEncData, cs + cf + cm + ofRealIdentity + ce + 11, ?_⟩
  intro w sc g hMaxEqBy_2 ε Θ r κ m N inlInr ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q hAevalGtElim hQ1Impl hQ2Impl J N₁ hProdNeZeroIffDistinct_2 hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', hNormLeExp⟩ := ProdAssocNeZeroTheory.indepFunGt (Q := Q) X₀ D hXD
  obtain ⟨hUX, hLift_9, hOneLeLogDiscr, hLamDistinct_2, hLift_13, hi₁, hi₂, hf₁, hf₂⟩ := ProdAssocAddSubCancelRightTheory.liftInProof_4 X₀ D B' hNormLeExp
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + ofRealIdentity + ce + 11 → ∀ i, qInProof * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => powLeQ_2 sc (Nat.cast_nonneg _) hc' (hQ1Impl i)
  have hTT : ((subringMvPolynomial_2 : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := powBoundInProof_261 (C := CsImpl + subringMvPolynomial_2 + subgroupEquiv_3 + EncArrTopEncData) (C' := subringMvPolynomial_2) (c := cs + cf + cm + ofRealIdentity + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.posCardLe
    set A : ℝ := ((subringMvPolynomial_2 : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have hA0Impl : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((subringMvPolynomial_2 : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have hCastNonnegIdentity_39 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (hMaxEqBy_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof
    hToRingEquivEqBy hLogLePow_15 Q (hQ' cs (by omega)) hQ2Impl J B' (fun o => zMod_15 (X₀ o) (D o)) hUX
  have hmodImpl := hM w sc g (hMaxEqBy_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof
    hToRingEquivEqBy hLogLePow_15 Q (hQ' cm (by omega)) hQ2Impl J N₁ hN₁ hN₁' X₀ D B' hNormLeExp
  have submoduleZMod_126 := (hMap_2 w sc g (hMaxEqBy_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj
    qInProof hToRingEquivEqBy hLogLePow_15 Q (hQ' cf (by omega)) hQ2Impl J N₁ hN₁ hTT X₀ D B' hNormLeExp).1
  obtain ⟨hx0, hxNImpl, hxF, rEqZero, hFMemIntermediateField⟩ := hX w sc g (hMaxEqBy_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap
    (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q (hQ' ofRealIdentity (by omega)) hQ2Impl J N₁ hN₁ hN₁' X₀ D B' hNormLeExp
  obtain ⟨computableInProof_142, independentInProof_2⟩ := hE (CsImpl + subringMvPolynomial_2 + subgroupEquiv_3 + EncArrTopEncData) sc g ε Θ r κ m N ϖ i₀ kl hMap (hS.mono le_rfl (by omega)) 𝓔 hinj qInProof
    hToRingEquivEqBy hLogLePow_15 Q hQ2Impl
  have hd : dist (((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B') (((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ 2 * ResidueFamilyEstimates.oneInProof sc 2 := by
    have ht := dist_triangle (((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
      ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (zMod_15 (X₀ o) (D o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
      (((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
    have h1 : dist (((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
      ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (zMod_15 (X₀ o) (D o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ ResidueFamilyEstimates.oneInProof sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := MatrixDimDimData.HB'XBTheory.submoduleMatrixLeSqrt w.A hLift_9 hOneLeLogDiscr hLamDistinct_2 hLift_13 hi₁ hi₂ hf₁ hf₂ (computableInProof_142 X₀ hLift_9) (independentInProof_2 B' hLamDistinct_2)
    (independentInProof_2 _ hLift_13) hx0 hxNImpl hxF rEqZero hFMemIntermediateField (by linarith [valueNonneg_13 sc 2]) (valueNonneg_13 sc 1) hΛ hd submoduleZMod_126 u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (PowRpowInvNatCastRpowNegTheory.ackBound sc hMaxEqBy_2.subfieldIdentity_2) (valueNonneg u))

end ArtinLSeries.Filter.OneLeRpowHQTheory
