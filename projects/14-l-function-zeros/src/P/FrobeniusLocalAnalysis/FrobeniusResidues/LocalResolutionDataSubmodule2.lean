module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityDvd
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinrankBoundIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NatCastSelfHJTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubmodule_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : MeasurableBddAboveCarrier L) (c : ν → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.MatrixPosCardBitsData m c₁ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m c₀ (E.P ^ e) → E.MatrixPosCardBitsData m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.MatrixPosCardBitsData m (c z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ c₁ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap c₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap c₀ _ Y ⊞₂ E.spanUniv c (fun _ => E.P ^ e) T))
        (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap c₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap c₀ _ (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.spanUniv c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := finrankBoundBound (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr hreImpl hf1 rEqZero mvPolynomialInProof_1067 hfc hR1 hR0Impl houseCoeff hS0 hS2 mvPolynomialInProof_11 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hd0Impl : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hreImpl
  have distInProof_14 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right hd0Impl _
  have hres : E.finrankBound r (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) = E.finrankBound r Y := by
    funext o j
    rw [NatCastZmodValPropTheory.finrankBoundEqZMod_2 E r distInProof_14]
    simp only [LocalResolutionData.submoduleExpIdentity_3, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let fpImpl : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → expIdentity E.w.D (E.P ^ e)) →+ expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × (ν → expIdentity E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective fpImpl := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have hHJ_2 : IsUniformLocal (fun o => (X o, Y o, fun z => T z o)) := IsUniformLocal.comp hU (cardEqFintypeCardCardSubtype fpImpl hfp)
  have hJImpl : E.LocalResolutionDataCondition (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X Y T) := AndTruePowDvdPowTheory.expIdentityMatrix E X Y T hHJ_2
  let TopGoodCutEqnData : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → expIdentity E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → expIdentity E.w.D (E.P ^ e))) ≃ (expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → expIdentity E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : IsUniformLocal (pairVariables (pairVariables Y H) TopGoodCutEqnData) := submoduleIndep hU e₁
  obtain ⟨hIndepIdentity_22, hR, hI⟩ := indepIff.1 h0
  have hrp := RingHomSurjectiveValCastOfLtTheory.finrankBound_14 E r hd0Impl Y H hIndepIdentity_22
  have hfunImpl : IsDeterminedBy (pairVariables (E.finrankBound r Y) H) (pairVariables Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.finrankBound r Y ω = E.finrankBound r Y ω' := by
      funext j
      rw [NatCastZmodValPropTheory.finrankBoundEqZMod, NatCastZmodValPropTheory.finrankBoundEqZMod, h1]
    show (E.finrankBound r Y ω, H ω) = (E.finrankBound r Y ω', H ω')
    rw [h3, h2]
  have h1 : IsUniformLocal (pairVariables (pairVariables (E.finrankBound r Y) H) TopGoodCutEqnData) := indepIff.2 ⟨hrp, hR, hI.mono hfunImpl (submoduleInjectiveSubmodule _)⟩
  have h3 := AndTruePowDvdPowTheory.zModGt_50 E hreImpl (E.finrankBound r Y) H X T h1
  have hJ' : E.LocalResolutionDataCondition (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    AndTruePowDvdPowTheory.expIdentityMatrix E X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have elimSym_2 : ∀ i, E.MatrixPosCardBitsData m (AndTruePowDvdPowTheory.afImpl c₁ c₀ cc i)
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, rEqZero, hfc z]
  have hScEqHn : ∀ i, E.MatrixPosCardBitsData m (AndTruePowDvdPowTheory.afImpl c₁ c₀ cc i)
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, mvPolynomialInProof_1067, hfc z]
  have flagInProof : ∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (AndTruePowDvdPowTheory.afImpl c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, hR0Impl, houseCoeff z]
  have hCardBound_12 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have hByIdentity_75 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, mvPolynomialInProof_11, hS0]
  have hpr : ∀ i, eventProbability (fun o => E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : eventProbability (fun o => E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show eventProbability (fun o => E.finrankBound r X o ≠ E.finrankBound r X o) = 0
        simp [eventProbability]
      · show eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [eventProbability]
      · show eventProbability (fun o => E.finrankBound r (T z) o ≠ E.finrankBound r (T z) o) = 0
        simp [eventProbability]
    rw [h0]
    have := E.sc.valuePos_2
    linarith
  have key := hM E hE m r (AndTruePowDvdPowTheory.afImpl c₁ c₀ cc)
    (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X Y T)
    (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (AndTruePowDvdPowTheory.finrankLeNcard E hν) elimSym_2 hScEqHn flagInProof hCardBound_12 hByIdentity_75 hJImpl hJ' hpr
  rw [AndTruePowDvdPowTheory.matrixIdentity_402 E m c₁ c₀ cc _ _ _ X Y T elimSym_2 hJImpl,
    AndTruePowDvdPowTheory.matrixIdentity_402 E m c₁ c₀ cc _ _ _ X (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) T hScEqHn hJ']
  exact key

end ArtinLSeries.LocalResolutionData.NatCastSelfHJTheory

end
