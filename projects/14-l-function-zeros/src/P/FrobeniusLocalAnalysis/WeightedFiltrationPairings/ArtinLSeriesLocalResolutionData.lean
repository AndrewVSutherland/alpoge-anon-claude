module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ValuationPrimesBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.ToExtFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def powBoundInProof_1679 {M : ℕ} (hAuxBnd powBoundInProof_14 : ℕ) : Option (Fin M) → ℕ
  | none => hAuxBnd
  | some _ => powBoundInProof_14

instance instNeZeroPowBound_3 {M hAuxBnd powBoundInProof_14 : ℕ} [NeZero hAuxBnd] [NeZero powBoundInProof_14] :
    ∀ i : Option (Fin M), NeZero (powBoundInProof_1679 (M := M) hAuxBnd powBoundInProof_14 i)
  | none => ‹_›
  | some _ => ‹_›

def submoduleExpIdentity_30 {D : Type} {M hAuxBnd powBoundInProof_14 : ℕ} (U : MixedSampleSpace → expIdentity D hAuxBnd) (T : Fin M → MixedSampleSpace → expIdentity D powBoundInProof_14) :
    ∀ i : Option (Fin M), MixedSampleSpace → expIdentity D (powBoundInProof_1679 hAuxBnd powBoundInProof_14 i)
  | none => U
  | some k => T k

def expIdentityPowBound (D : Type) (M hAuxBnd powBoundInProof_14 : ℕ) :
    (expIdentity D hAuxBnd × (Fin M → expIdentity D powBoundInProof_14)) ≃ ∀ i : Option (Fin M), expIdentity D (powBoundInProof_1679 hAuxBnd powBoundInProof_14 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

def artinLSeriesLocalResolutionData_17 {M : ℕ} (a b : MeasurableBddAboveCarrier L) : Option (Fin M) → MeasurableBddAboveCarrier L
  | none => a
  | some _ => b

theorem expIdentityLeMul (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : MixedSampleSpace → expIdentity E.w.D F.q,
      IsUniformLocal (fun ω => (X₀ ω, fun k => F.elimInProof_4 k ω)) →
      MatrixDerivationCondition E.w.toExt E.sc.T F.spanUniv_3 ∧ MatrixDerivationCondition E.w.toExt E.sc.T (spanUniv_13 F) ∧
        dist (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F)) L2Point.o ≤ E.A * E.sc.T := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ArtinLSeries.ToExtSuffixConsTheory.valuationPrimesBound (L := L) (κ + 1)
  obtain ⟨c₂, h₂⟩ := ArtinLSeries.LocalResolutionData.residueIdentityLeTop (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM X₀ hU => ?_⟩
  classical
  haveI := F.hq
  haveI := F.hq₁
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  obtain ⟨elimSym_2, -⟩ := h₂ E (hE.mono (le_max_right _ _)) F
  have xEqZero : E.MatrixPosCardBitsData F.m F.y F.q₁ := elimSym_2 F.y (by simp) F.q₁ (by simp)
  have fs : E.MatrixPosCardBitsData F.m F.s F.q₁ := elimSym_2 F.s (by simp) F.q₁ (by simp)
  have subringInProof_8 : E.MatrixPosCardBitsData F.m F.residueIdentity F.q := elimSym_2 F.residueIdentity (by simp) F.q (by simp)
  let XXImpl : ∀ i, MixedSampleSpace → expIdentity E.w.D (powBoundInProof_1679 F.q F.q₁ i) := submoduleExpIdentity_30 X₀ F.elimInProof_4
  have hJImpl : IsUniformLocal fun ω i => XXImpl i ω := by
    have h' := submoduleIndep hU (expIdentityPowBound E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := iffCardSubmoduleIndep.1 hJImpl
  have hZBound_4 : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hp : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hZ1
  have hMLeZ : (F.M : ℝ) ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hM1 : (F.M : ℝ) + 1 ≤ E.Z ^ (κ + 1) := by rw [pow_succ]; nlinarith
  have hCardEqFinrank : (Fintype.card Empty : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by
    rw [Finset.univ_eq_empty]; exact ZeroFreeHalfPlane.spanEqZero_8 u
  have indepFunGt : ∀ a : MeasurableBddAboveCarrier L, E.MatrixPosCardBitsData F.m a F.q₁ →
      MatrixDerivationCondition E.w.toExt E.sc.T (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 k)) := by
    intro a ha
    have ht := h₁ E hCoeffMemExpBound (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.elimInProof_4 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 0) (by rw [Fintype.card_fin]; exact hMLeZ) hCardEqFinrank (fun _ => ha)
      (fun k => hX'.1 (some k)) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simpa only [one_smul, h0, boxEqTop] using ht.1
  have hfo : ∀ i, E.MatrixPosCardBitsData F.m (artinLSeriesLocalResolutionData_17 (M := F.M) F.residueIdentity F.s i) (powBoundInProof_1679 F.q F.q₁ i) := by
    intro i
    rcases i with _ | _
    · exact subringInProof_8
    · exact fs
  have addBound_7 := h₁ E hCoeffMemExpBound (ν := Option (Fin F.M)) (μ := Empty) F.m (artinLSeriesLocalResolutionData_17 F.residueIdentity F.s) (powBoundInProof_1679 F.q F.q₁) XXImpl
    (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact hM1) hCardEqFinrank hfo hX'.1
    (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have hx : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (artinLSeriesLocalResolutionData_17 F.residueIdentity F.s i) (powBoundInProof_1679 F.q F.q₁ i) (XXImpl i)) ∧
      IsFixedByStabilizer (XXImpl i) (E.ℛ.fractionRingAlgebraMap (artinLSeriesLocalResolutionData_17 F.residueIdentity F.s i) (powBoundInProof_1679 F.q F.q₁ i) (XXImpl i)) := by
    intro i
    have hTm : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (artinLSeriesLocalResolutionData_17 F.residueIdentity F.s i) :=
      ⟨(hfo i).1, (hfo i).2.1, E.g, E.logBound, E.hMulLeB, (hfo i).2.2.2.1⟩
    exact ⟨E.ℛ.topInProof_2 (XXImpl i) hTm (hfo i).2.2.2.2 (hX'.1 i), E.ℛ.fix (XXImpl i) hTm (hfo i).2.2.2.2 (hX'.1 i)⟩
  haveI : E.w.W.IsDense := E.w.toSubmoduleMaskElimMaskData.isDense
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hX'.2 hx
  have huniv : (Finset.univ : Finset (Option (Fin F.M))) =
      insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; rcases i with _ | _ <;> simp
  have hsum : boxSum Finset.univ (fun i => E.ℛ.fractionRingAlgebraMap (artinLSeriesLocalResolutionData_17 F.residueIdentity F.s i) (powBoundInProof_1679 F.q F.q₁ i) (XXImpl i)) =
      E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F := by
    rw [huniv, spanIdentity_4 spanInProof_19 (by simp) (fun i _ => hmem i),
      ZeroFreeHalfPlane.spanIdentity_68 spanInProof_19 _ _ (fun i _ => hmem i)]
    rfl
  have frameInProof_2 : MatrixDerivationCondition E.w.toExt E.sc.T (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F) := by
    rw [← hsum]
    simpa only [one_smul, h0, boxEqTop] using addBound_7.1
  refine ⟨indepFunGt F.y xEqZero, indepFunGt F.s fs, ?_⟩
  refine le_trans (le_of_eq (E.S.surjectiveIffValuation.distIdentity_5 _)) ?_
  refine (L2Filtration.rBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _).trans ?_
  rw [valuationIdentity_3]
  exact mul_le_mul_of_nonneg_left frameInProof_2.2 (NNReal.coe_nonneg _)

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.ToExtFixTheory

end
