module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixEqZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem supportIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → MixedSampleSpace → expIdentity E.w.D E.top, E.LocalResolutionDataCondition W →
    (∀ i, eventProbability (fun ω => E.finrankBound (2 * F.r) (W i) ω ≠ E.submoduleExpIdentity_6 (matrixInProof_183 (Fin F.M)) (2 * F.r) F.submoduleExpIdentity_2 i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : MeasurableBddAboveCarrier L) (w : Fin F.M → ℝ≥0), MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a₀ → MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₀ F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k)))
        (E.S.polynomialIdentity (E.spanUniv (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := localResolutionDataMatrix_3 hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := residueIdentityLeTop (L := L)
  obtain ⟨c₃, h₃⟩ := idealInclusionLeLog (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ hTopEqBy hle₁ hw => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨elimSym_2, hCardBound_12, -, -⟩ := h₂ E monicInProof_35 F
  obtain ⟨rangeConst, hDistEqBy_12, htsImpl, hts', coeffInProof_52, hfm, hgm⟩ := h₃ E hMonoIdentity F
  have hHts : E.MatrixPosCardBitsData F.m F.y F.q := elimSym_2 F.y (by simp) F.q (by simp)
  have hHts_2 : E.MatrixPosCardBitsData F.m F.y F.q₁ := elimSym_2 F.y (by simp) F.q₁ (by simp)
  have hTopIdentity_6 : E.MatrixPosCardBitsData F.m F.c E.top := elimSym_2 F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → MeasurableBddAboveCarrier L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → MeasurableBddAboveCarrier L := fun i => i.elim 0 fun j => w j • F.c
  have hfaImpl : ∀ i, E.MatrixPosCardBitsData F.m (a i) (F.elimInProof_9 i) := by
    intro i
    cases i with
    | none =>
      unfold LocalResolutionData.MatrixPosCardBitsData
      exact ⟨hHts.1, hHts.2.1, hHts.2.2.1, ha₀, hHts.2.2.2.2⟩
    | some _ =>
      unfold LocalResolutionData.MatrixPosCardBitsData
      exact ⟨hHts_2.1, hHts_2.2.1, hHts_2.2.2.1, ha₁, hHts_2.2.2.2.2⟩
  have hfc : ∀ i, E.MatrixPosCardBitsData F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m (0 : MeasurableBddAboveCarrier L) := h0 ▸ singleSumEqSingleEq hTopIdentity_6.2.2.2.1 zero_le_one
      unfold LocalResolutionData.MatrixPosCardBitsData
      exact ⟨hTopIdentity_6.1, hTopIdentity_6.2.1, hTopIdentity_6.2.2.1, hon, hTopIdentity_6.2.2.2.2⟩
    | some j =>
      unfold LocalResolutionData.MatrixPosCardBitsData
      exact ⟨hTopIdentity_6.1, hTopIdentity_6.2.1, hTopIdentity_6.2.2.1, singleSumEqSingleEq hTopIdentity_6.2.2.2.1 (hw j), hTopIdentity_6.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.idealInclusion F.topInProof_30 τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact hTopEqBy τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.idealInclusion F.logInProof_92 τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (rangeConst τ j' μ')
  have hElimEqBy_13 : ∀ i, E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) (F.elimInProof_9 i) := by
    intro i
    cases i with
    | none => exact hCardBound_12 F.q (by simp)
    | some _ => exact hCardBound_12 F.q₁ (by simp)
  have hTopIdentity_36 : ∀ _ : Option (Fin F.M), E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) E.top := fun _ => hCardBound_12 E.top (by simp)
  have hJImpl : E.LocalResolutionDataCondition F.submoduleExpIdentity_2 := (elimCoeffIdentity F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have hZImpl := E.hZBound
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
    have hPowEqLeTrans_11 : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left hZImpl hPowEqLeTrans_11
    push_cast
    linarith
  have hX' := iffCardSubmoduleIndep.1 hJImpl
  have hxo : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) ∧ IsFixedByStabilizer (F.submoduleExpIdentity_2 i) (E.ℛ.fractionRingAlgebraMap (a i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) := by
    intro i
    have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (a i) :=
      ⟨(hfaImpl i).1, (hfaImpl i).2.1, E.g, E.logBound, E.hMulLeB, (hfaImpl i).2.2.2.1⟩
    exact ⟨E.ℛ.topInProof_2 (F.submoduleExpIdentity_2 i) hT (hfaImpl i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.submoduleExpIdentity_2 i) hT (hfaImpl i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.spanUniv a F.elimInProof_9 F.submoduleExpIdentity_2 =
      E.ℛ.fractionRingAlgebraMap a₀ F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a₁ F.q₁ (F.elimInProof_4 k) :=
    HfHyTheory.spanIdentity_26 hJImpl (fun i => E.ℛ.fractionRingAlgebraMap (a i) (F.elimInProof_9 i) (F.submoduleExpIdentity_2 i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E hCoeffMemExpBound F.m (2 * F.r) F.topInProof_30 F.logInProof_92 a cc (matrixInProof_183 (Fin F.M)) F.elimInProof_9 (fun _ => E.top) F.submoduleExpIdentity_2 W
    (Or.inr rfl) hcard F.hOneLeM F.realInProof_10 F.m_le_n hfm hgm hDistEqBy_12 coeffInProof_52 htsImpl hts' hfaImpl hfc hac hcc hElimEqBy_13 hTopIdentity_36
    hJImpl hW hres
  rw [hsum] at key
  exact key

end ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory

end
