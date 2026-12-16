module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
public import P.GaloisReductionEstimates.LiftingModels.RangeIoiLeMatrix
public import P.GaloisReductionEstimates.LiftingModels.IndepGt
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringNeZero
public import P.LogMeasureWeights.ConePointAverages.PowIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rangeIoiGe (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IntegralIdentityLogCondition N), (∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) →
    ∀ Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α), IsUniformLocal (fun o α => Ls α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - sc.T ^ (-4 : ℤ)) ≤
        conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (Ls α)) t) := by
  obtain ⟨c₁, h₁⟩ := TEqIndepTheory.rangeIoiLeMatrix hH
  refine ⟨c₁, fun c hc cF w sc g realInProof σ p κ _ _ K N _ hN hCardBound_12 Ls hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g realInProof σ p κ K N hN hCardBound_12 Ls hU
  calc ∑ α, (t α : ℝ) * (rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (Ls α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, conePairing (t α • entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (Ls α))) (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [matrixIdentity_4, matrixIdentity]
    _ ≤ conePairing (boxSum Finset.univ fun α => t α • entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (Ls α)))
          (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) :=
        ZeroFreeHalfPlane.Cone.ConeOnePointTheory.matrixBound_11 _ _ _
    _ = conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (Ls α)) t) := by
        rw [matrixIdentity]; rfl

theorem mulBoundInProof_109 (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IntegralIdentityLogCondition N), (∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) →
    ∀ (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (naturalInProof_75 : ℕ) [NeZero naturalInProof_75] (X : MixedSampleSpace → expIdentity w.D (N α₀))
      (Y : MixedSampleSpace → expIdentity w.D naturalInProof_75), K.NumberFieldCloseLogHeightSetupData naturalInProof_75 → naturalInProof_75 * K.Γ ≤ N α₀ →
      IsUniformLocal (fun o => ((fun α : {α // α ≠ α₀} => Ls α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      Ls α₀ = w.submoduleSubfieldZMod 1 X (fun o => u * w.submoduleInProof_5 1 Y o) →
      conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (entropyFiltration (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := expIdentityEqW hH
  obtain ⟨c₃, hZImpl⟩ := TEqIndepTheory.existsValuationSubringNeZero_2 hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g realInProof σ p κ _ _ K α₀ N _ hN hCardBound_12 Ls naturalInProof_75 _ X Y indepInProof_45 _ hU u hu _ hsh => ?_⟩
  obtain ⟨presheafInProof_2, overIndep_2⟩ := TEqIndepTheory.indepGt_12 K α₀ N hCardBound_12 Ls naturalInProof_75 X Y indepInProof_45 hU u hu hsh
  have hXY : IsUniformLocal (fun o => (X o, Y o)) := IsUniformLocal.snd hU
  have evalInProof_31 : IsUniformLocal X := IsUniformLocal.computableGt hXY
  have hConstantZeroIdentity : IsUniformLocal (fun o => fun α : {α // α ≠ α₀} => Ls α o) := IsUniformLocal.computableGt hU
  have hPrimrecSuccEqZero_7 : Indep (fun o => fun α : {α // α ≠ α₀} => Ls α o) X :=
    (IsUniformLocal.pEqZero hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, realInProof_184, -, realInProof_183, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g realInProof σ p κ K α₀ N hN hCardBound_12 Ls presheafInProof_2 X evalInProof_31.1 overIndep_2
  have h0 := hZImpl c (le_of_max_le_right hc) cF w sc g realInProof σ p κ K α₀ N hN hCardBound_12 Ls X evalInProof_31 hConstantZeroIdentity hPrimrecSuccEqZero_7 L₀ realInProof_184 realInProof_183
  set y := w.resInProof p (K.U.rationalPointEqOne N hN Ls)
  set y' := w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α₀ L₀))
  set F := entropyFiltration (w.A.res p.1.P) X
  have sqrtLog_7 : radius F ≤ √sc.T := by
    have h1 : radius F ^ 2 = Real.log (Fintype.card (expIdentity w.D (N α₀))) := by
      rw [radius_sq_entropyFiltration_eq_entropy evalInProof_31.1, evalInProof_31.H]
    have h2 : Real.log (Fintype.card (expIdentity w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (hCardBound_12 α₀).2.2.2
      have : realInProof ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.hRealBound]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (valueNonneg F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : conePairing F y - conePairing F y' ≤ radius F * dist y y' := matrixLeDist F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [matrixIdentity F y, matrixIdentity F y'] at hsub
  calc conePairing y F ≤ conePairing y' F + radius F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul sqrtLog_7 hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
