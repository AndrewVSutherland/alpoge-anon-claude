module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.IcoBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataNeZero (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁)) → i + E.m₁ < E.intermediateFieldAlgebraicClosure → f ≤ r →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i f)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i f)) q X) * radius (E.icoInProof σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ i f)) q X)
          (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.toNNRealInProof_13 σ r (E.logInProof_8 (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := icoBound_2 hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr realInProof_34 hmn hσ hMulEqSubMem algebraMapInProof_146 hst mLeN_4 hi hf hadm hCardBound_12 hq hX
  have hOneBound_29 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hMLeN_2 : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := hCardBound_12.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos hMLeN_2 hOneBound_29).ne'⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨elimInProof_4, hXs⟩ := expIdentityGtElim (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hMle : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have h1Impl := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.NeZeroSubmoduleExpIdentityMLeNData :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, elimInProof_4 := elimInProof_4,
      q₁_eq := rfl, addBound_30 := hM1, hOneLeM := h1, r_le := hr, realInProof_10 := realInProof_34, m_le_n := hmn,
      antitoneInProof := hσ, hMulBound := hMulEqSubMem, hEqInProof_4 := algebraMapInProof_146, hAddIdentity_7 := hst, hAddLeExp := mLeN_4, fderivIdentityLtPow := hi, valuationLeOne_2 := hf,
      adm := hadm, side := hCardBound_12, diagonalLePow := hq, valuationIdentity_2 := hXs }
  exact hc E hE F (Nat.le_ceil x) hMle

end ArtinLSeries.LocalResolutionData

end
