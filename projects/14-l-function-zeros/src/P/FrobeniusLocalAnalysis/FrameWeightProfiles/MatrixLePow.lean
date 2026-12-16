module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.NLeMToNNRealLeToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NLeMHantiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixLePow_25 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomialSubringCondition L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : MixedSampleSpace → expIdentity E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.NLeMDepthLeDisjointNLeMData f n m F Λ → f a τ i ≠ 0 →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * F) q → IsUniformLocal X →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F
               (E.logInProof_8 (τ, i)))) q X))
        (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F (E.logInProof_8 (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinLSeries.LocalResolutionData.localResolutionDataMatrix_3 hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI hfaImpl hAdm hPosIdentity hX => ?_⟩
  obtain ⟨-, hFV, hSubMemIdeal, -, -, hIdealInclusionEqBy_2, hPrimeFactorsIdentity_2, hCombEqSubMem, hdR, hap, coeffInProof_52, hUnivRangeIdentity, hLogEqBy_167⟩ := logIdentity_65 E hI hfaImpl hAdm
  have hS : E.NumberFieldCloseLogHeightSetupData m F q := E.oneLeIffNeZeroNeZero hPosIdentity
  have hm1 : 1 ≤ m := hI.nBound.trans hI.n_le_m
  have hJImpl : E.LocalResolutionDataCondition (fun _ : Option Empty => X) := by
    unfold LocalResolutionData.LocalResolutionDataCondition
    exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, eventProbability (fun ω => E.finrankBound F ((fun _ : Option Empty => X) j) ω ≠
      E.submoduleExpIdentity_6 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.submoduleExpIdentity_6 1 F (fun _ : Option Empty => X) j ω = E.finrankBound F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [LocalResolutionData.submoduleExpIdentity_6]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : eventProbability (fun _ : MixedSampleSpace => False) = 0 := by simp [eventProbability]
    rw [h0]
    have := E.sc.valuePos_2
    positivity
  have h := h₁ E hE (μ := Empty) m F (artinLSeriesLocalResolutionData (E.logInProof_8 (τ, i)).1 (E.logInProof_8 (τ, i)).2 F)
    (logInProof_110 E F (E.logInProof_8 (τ, i)))
    (fun _ => E.coneAckMembershipNe (E.toNNRealInProof_13 (E.localStarCondition (artinLSeriesLocalResolutionData_3 f) (E.logInProof_8 (τ, i))) F (E.logInProof_8 (τ, i))))
    (fun _ => E.coneAckMembershipNe (artinLSeriesLocalResolutionData_11 E (E.localStarCondition (artinLSeriesLocalResolutionData_3 f)) F (E.logInProof_8 (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.realInProof_10 hI.natAbsLeSubgroup hCombEqSubMem hdR hap coeffInProof_52 hUnivRangeIdentity hLogEqBy_167
    (fun _ => hFV) (fun _ => hSubMemIdeal) (fun _ => hIdealInclusionEqBy_2) (fun _ => hPrimeFactorsIdentity_2) (fun _ => hS) (fun _ => hS) hJImpl hJImpl hpr
  simpa [LocalResolutionData.spanUniv, Finset.univ_unique, spanIdentity_8] using h

end ArtinLSeries.LocalResolutionData.NLeMHantiTheory

end
