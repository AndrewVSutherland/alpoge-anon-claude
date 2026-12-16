module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataNeZero2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
public import P.GaloisReductionEstimates.LocalResidueTowers.DistIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.EvalAddMonoidHomProdMapTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addIdentity_1199 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) (o : MixedSampleSpace) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.submoduleExpIdentity_2 o c).val := by
  have hPrimrecSuccEqZero_3 : (F.X.submoduleExpIdentity_2 o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.cardOnePoint := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.submoduleExpIdentity_2 o c).val < F.S.N 0 := by
    rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.mulIdentity_95]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.submoduleExpIdentity_2 o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [LocalImpl.ZeroEmodSubEmodTheory.RedData.X, LocalImpl.ZeroEmodSubEmodTheory.RedData.posOfNeZero, LocalImpl.ZeroEmodSubEmodTheory.RedData.T,
      LocalImpl.ZeroEmodSubEmodTheory.mulEqSubmonoid]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem matrixLePow_28 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      conePairing (E.S.polynomialIdentity F.B) (E.S.polynomialIdentity (entropyFiltration E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := ArtinLSeries.LocalResolutionData.localResolutionDataNeZero_3 (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := ArtinLSeries.LocalResolutionData.valuationPrimesBound (L := L) 6
  obtain ⟨c₃, h₃⟩ := distIdentity_78 (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have hE1 : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMap_3 : E.SubringLamCondition c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E hMap_3 F
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hByIdentity_52 : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 F.X.V) := by
    let f : expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+ expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact IsUniformLocal.comp F.X.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)
  have hV : IsUniformLocal F.X.V := (indepIff.mp hByIdentity_52).2.1
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → expIdentity E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+
        expIdentity E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype g hg)
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.Ω
    rw [F.intermediateFieldIdentity_5, F.r_eq]
    exact dvd_mul_right _ _
  have hValuePos_34 : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.finrankBound F.r (F.X.X 0) o = E.finrankBound F.r F.X.submoduleExpIdentity_2 o := fun o => by
    funext j
    rw [RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2, RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2, addIdentity_1199 E F o j]
    push_cast
    rw [hValuePos_34, zero_mul, zero_add]
  have hEV : IsUniformLocal (fun ω => ((fun _ : Unit => E.finrankBound F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : IsUniformLocal (pairVariables (E.finrankBound F.r F.X.submoduleExpIdentity_2) F.X.V) :=
      RingHomSurjectiveValCastOfLtTheory.finrankBound_14 E F.r hdvd F.X.submoduleExpIdentity_2 F.X.V hByIdentity_52
    let f : expIdentity E.w.D (E.P ^ F.r) × expIdentity E.w.D F.S.cardOnePoint →+ (Unit → expIdentity E.w.D (E.P ^ F.r)) × expIdentity E.w.D F.S.cardOnePoint :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.finrankBound F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (pairVariables (E.finrankBound F.r F.X.submoduleExpIdentity_2) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact IsUniformLocal.comp h0 (cardEqFintypeCardCardSubtype f hf)
  have hJImpl : E.LocalResolutionDataCondition (fun _ : Unit => F.X.X 0) := by
    let g : expIdentity E.w.D (F.S.N 0) →+ (Unit → expIdentity E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact IsUniformLocal.comp hClosedBallMembership (cardEqFintypeCardCardSubtype g hg)
  have differentiableOnEqExp : Real.log (Fintype.card (expIdentity E.w.D F.S.cardOnePoint)) ≤ E.Z ^ 6 := by
    rw [← powEqLog E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (valueNonneg _) hVn 2
  have honeImpl : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hZ1
  have hT := h₂ E hE2Impl (ν := Unit) (μ := Unit) F.m (fun _ => E.coneAckMembershipNe F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => expIdentity E.w.D F.S.cardOnePoint) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) honeImpl honeImpl
    (fun _ => F.topBound_2) (fun _ => hClosedBallMembership) (fun _ => hV) (fun _ => differentiableOnEqExp) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, SupportSingleSubsetIsDenseTheory.spanIdentity_8, SupportSingleSubsetIsDenseTheory.spanIdentity_8, RadialMetricAction.zero_smul',
    one_smul, RadialMetricAction.xIdentity] at hT
  have memStabilizerIff : IsFixedByStabilizer F.X.V (entropyFiltration E.w.W F.X.V) := submoduleMatrix_3 hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.natAbsLeSubgroup) F.realInProof_11
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.realInProof_11) (le_self_pow₀ hZ1 (by norm_num))
  have hPowEqMono_8 : radius (entropyFiltration E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ hZ1 (by norm_num))
  have hpr : ∀ i : Unit, eventProbability (fun ω => (fun _ : Unit => E.finrankBound F.r (F.X.X 0)) i ω ≠
      E.finrankBound F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.finrankBound F.r (F.X.X 0) ω ≠ E.finrankBound F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show eventProbability (fun ω => E.finrankBound F.r (F.X.X 0) ω ≠ E.finrankBound F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : eventProbability (fun _ : MixedSampleSpace => False) = 0 := by simp [eventProbability]
    rw [hp0]
    exact div_nonneg E.sc.valuePos_2.le (by norm_num)
  have h := h₁ E hE1 (ν := Unit) F.m F.r (fun _ => E.coneAckMembershipNe F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.finrankBound F.r (F.X.X 0)) F.X.V (entropyFiltration E.w.W F.X.V) honeImpl hm hr (fun _ => F.topBound_2) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) hJImpl hEV hpr hT hPowEqMono_8 memStabilizerIff
  have hs : E.spanUniv (fun _ : Unit => E.coneAckMembershipNe F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold LocalResolutionData.spanUniv
    rw [Finset.univ_unique, SupportSingleSubsetIsDenseTheory.spanIdentity_8]
    rfl
  rwa [hs] at h

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.EvalAddMonoidHomProdMapTheory

end
