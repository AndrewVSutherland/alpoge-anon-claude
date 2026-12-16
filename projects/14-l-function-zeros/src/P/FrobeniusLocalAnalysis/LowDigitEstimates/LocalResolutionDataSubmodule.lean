module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinrankBoundIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SpanIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubmodule_8 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ Y ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity X Y) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.coeffIdentity X Y)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := finrankBoundBound (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr hreImpl hs rEqZero hValueEqZero_26 hf1 hHf1Identity hfb hR0Impl hR1 hRb hS0 mvPolynomialInProof_11 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) := NatCastZmodValPropTheory.oneLeIffNeZeroNeZero_2 hS0 mvPolynomialInProof_11
  have hPowIdentity_386 : E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 4) := NatCastZmodValPropTheory.artinLSeriesLocalResolutionData_12 rEqZero hHf1Identity
  have hres : E.finrankBound r (E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.coeffIdentity X Y)) =
      E.finrankBound r Y := NatCastZmodValPropTheory.finrankBoundIdentity_44 E hreImpl (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.toSubmoduleMaskElimMaskData.isDense
  let a : Option (Option ι) → MeasurableBddAboveCarrier L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := NatCastZmodValPropTheory.powBoundInProof_281 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := NatCastZmodValPropTheory.powBoundInProof_281 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let submoduleExpIdentity_4 : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i) := NatCastZmodValPropTheory.submoduleExpIdentity_20 (E.coeffIdentity X Y) Y T
  let submoduleExpIdentity_35 : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i) := NatCastZmodValPropTheory.submoduleExpIdentity_20 (E.coeffIdentity X Y)
    (E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.coeffIdentity X Y)) T
  have hJImpl : E.LocalResolutionDataCondition submoduleExpIdentity_4 :=
    NatCastZmodValPropTheory.submoduleIndepExpIdentityGt_2 _ _ _ (NatCastZmodValPropTheory.coeffIdentityGt_4 E X Y H H' T hU)
  have hJ' : E.LocalResolutionDataCondition submoduleExpIdentity_35 :=
    NatCastZmodValPropTheory.submoduleIndepExpIdentityGt_2 _ _ _ (NatCastZmodValPropTheory.coeffIdentityGt_2 E r e hreImpl X Y H H' T hU)
  have elimSym_2 : ∀ i, E.MatrixPosCardBitsData m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, rEqZero, hfb z]
  have hScEqHn : ∀ i, E.MatrixPosCardBitsData m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, hPowIdentity_386, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (XXImpl : ∀ i, MixedSampleSpace → expIdentity E.w.D (qq i)),
      E.LocalResolutionDataCondition XXImpl → (∀ i, E.MatrixPosCardBitsData m (a i) (qq i)) →
      E.spanUniv a qq XXImpl = E.ℛ.fractionRingAlgebraMap (a none) (qq none) (XXImpl none) ⊞₂ E.ℛ.fractionRingAlgebraMap (a (some none)) (qq (some none)) (XXImpl (some none)) ⊞₂
        boxSum Finset.univ fun z => E.ℛ.fractionRingAlgebraMap (a (some (some z))) (qq (some (some z))) (XXImpl (some (some z))) := by
    intro qq _ XXImpl hX hF
    have hX' := iffCardSubmoduleIndep.1 hX
    have hx : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a i) (qq i) (XXImpl i)) ∧ IsFixedByStabilizer (XXImpl i) (E.ℛ.fractionRingAlgebraMap (a i) (qq i) (XXImpl i)) := by
      intro i
      have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.logBound, E.hMulLeB, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.topInProof_2 (XXImpl i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (XXImpl i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hX'.2 hx
    exact NatCastZmodValPropTheory.spanIdentity_82 spanInProof_19 _ hmem
  have e1 := reg submoduleExpIdentity_4 hJImpl elimSym_2
  have e2 := reg submoduleExpIdentity_35 hJ' hScEqHn
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, eventProbability (fun o => E.finrankBound r (submoduleExpIdentity_4 i) o ≠ E.finrankBound r (submoduleExpIdentity_35 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : eventProbability (fun o => E.finrankBound r (submoduleExpIdentity_4 i) o ≠ E.finrankBound r (submoduleExpIdentity_35 i) o) = 0 := by
      rcases i with _ | _ | z
      · show eventProbability (fun o => E.finrankBound r (E.coeffIdentity X Y) o ≠ E.finrankBound r (E.coeffIdentity X Y) o) = 0
        simp [eventProbability]
      · show eventProbability (fun o => E.finrankBound r Y o ≠
          E.finrankBound r (E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.coeffIdentity X Y)) o) = 0
        rw [hres]
        simp [eventProbability]
      · show eventProbability (fun o => E.finrankBound r (T z) o ≠ E.finrankBound r (T z) o) = 0
        simp [eventProbability]
    rw [h0]
    have := E.sc.valuePos_2
    linarith
  have hCardBound_12 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have hByIdentity_75 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, mvPolynomialInProof_11, hS0]
  have flagInProof : ∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, hR0Impl, hRb z]
  have key := hM E hE m r a q q' submoduleExpIdentity_4 submoduleExpIdentity_35 hcard elimSym_2 hScEqHn flagInProof hCardBound_12 hByIdentity_75 hJImpl hJ' hpr
  rw [e1, e2] at key
  exact key

end ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory

end
