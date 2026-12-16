module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
public import P.GaloisReductionEstimates.LiftingModels.PowLtCard
public import P.GaloisReductionEstimates.LiftingModels.ElimInr
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.LiftingModels.IndepEqSetoid
public import P.GaloisReductionEstimates.LiftingModels.PowLeMatrix
public import P.GaloisReductionEstimates.LiftingModels.TopEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.KerDefPartTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quantitativeInProof_25 {Γ Δ : Type} {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : B.LocSetoidCondition Z) (h' : IsDeterminedBy Z' Z) :
    B.LocSetoidCondition Z' :=
  ⟨h.1.rootSharpMordellConjecture h', fun a b hab => h' a b (h.2 hab)⟩

theorem quantitativeInProof_24 {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy (pairVariables Z' Z) (pairVariables Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [pairVariables, h1, h2]

theorem rangeIoiLeMatrix (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IntegralIdentityLogCondition N), (∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) →
    ∀ Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α), IsUniformLocal (fun o α => Ls α o) → ∀ α : κ,
      rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - sc.T ^ (-4 : ℤ) ≤
        conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (Ls α))) := by
  obtain ⟨c₀, hc₀⟩ := expIdentityEqW hH
  refine ⟨max c₀ 1, fun c hc cF w sc g realInProof σ p κ _ _ K N _ hN hCardBound_12 Ls hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.isDense
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := TEqSumEmptyTheory.powLtCard K (le_trans (le_max_right _ _) hc) (hCardBound_12 α)
    (by linarith [sc.logBound_36.1])
  obtain ⟨hXLeExp, hOu, hIsIntegralEqBy_5⟩ := indepIff.mp (TEqSumEmptyTheory.zModGt_3 α hL)
  obtain ⟨m, R, aevalInProof_82, hAlgebraMapMembership, hkerImpl, hm⟩ := indepEqSetoid K hΓ (hCardBound_12 α) hXLeExp
  have hdimLe_2 : IsDeterminedBy (pairVariables (submoduleInProof_48 p (Ls α)) R) (Ls α) := fun a b h => by
    have h' : Setoid.ker (Ls α) a b := h
    rw [← hkerImpl] at h'
    exact h'
  have hEX : IsDeterminedBy (submoduleInProof_48 p (Ls α)) (Ls α) := fun a b h => congrArg Prod.fst (hdimLe_2 a b h)
  have commuteInProof_57 : IsDeterminedBy R (Ls α) := fun a b h => congrArg Prod.snd (hdimLe_2 a b h)
  have hMulIdentity_11 : Indep (pairVariables (submoduleInProof_48 p (Ls α)) R) (fun o (β : {β // β ≠ α}) => Ls β o) :=
    hIsIntegralEqBy_5.mono hdimLe_2 (fun _ _ h => h)
  have h2 := (Indep.elimInProof (hMulIdentity_11.symm.mono (fun _ _ h => h) (quantitativeInProof_24 _ _)) hAlgebraMapMembership.symm).1
  have hIndepGt_3 : Indep (submoduleInProof_48 p (Ls α)) (fun o => (R o, fun β : {β // β ≠ α} => Ls β o)) :=
    h2.symm.mono (fun _ _ h => h) (quantitativeInProof_24 _ _)
  obtain ⟨L₀, hIndepIff_6, hHdist_3, hHdist, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g realInProof σ p κ K α N hN hCardBound_12 Ls hL R aevalInProof_82.1 hIndepGt_3
  have hAintInProof : Indep R (fun o (β : {β // β ≠ α}) => Ls β o) := hIsIntegralEqBy_5.mono commuteInProof_57 (fun _ _ h => h)
  have hR2Impl := (Indep.elimInProof hHdist hAintInProof).2
  obtain ⟨submoduleInProof_70, hSubmoduleRangeIdentity_2, hSubmoduleRangeIdentity⟩ := IsUniformLocal.rangeIdentity aevalInProof_82 hR2Impl
  have hIndepIdentity_24 : Indep L₀ (fun o (β : {β // β ≠ α}) => Ls β o) :=
    hHdist.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : IsUniformLocal (fun o β => Function.update Ls α L₀ β o) :=
    TEqSumEmptyTheory.updateGt_2 Ls α (indepIff.mpr ⟨hIndepIff_6, hOu, hIndepIdentity_24⟩)
  have hoff' : submoduleInProof_70.LocSetoidCondition (fun o β => Function.update Ls α L₀ β o) := quantitativeInProof_25 hSubmoduleRangeIdentity (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), Ls β a = Ls β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨hTopInProof_3, hMatrixIdentity_9⟩ := topEqZero_4 K N hN (Function.update Ls α L₀) hU' submoduleInProof_70 hoff'
  obtain ⟨CharZeroGeneralTypeCondition, hRangeIdentity_63, hRangeIdentity_61⟩ := IsUniformLocal.rangeIdentity hXLeExp hIsIntegralEqBy_5
  have hSpanUniv := topInProof_26 K N hN Ls hL α CharZeroGeneralTypeCondition hRangeIdentity_63 hRangeIdentity_61
  have normAddLe : submoduleInProof_70.top w.W = entropyFiltration w.W R := by unfold FamElimInrDepNilData.top entropyFiltration; rw [hSubmoduleRangeIdentity_2]
  have eNNRealOfReal_9 : CharZeroGeneralTypeCondition.top w.W = entropyFiltration w.W (Ls α) := by unfold FamElimInrDepNilData.top entropyFiltration; rw [hRangeIdentity_63]
  have hLocIdentity_23 : Loc (submoduleInProof_48 p (Ls α)) := hXLeExp.1.rootSharpMordellConjecture hEX
  have hSubmoduleIdentity_53 : entropyFiltration w.W (Ls α) = entropyFiltration w.W (submoduleInProof_48 p (Ls α)) ⊞₂ submoduleInProof_70.top w.W := by
    rw [normAddLe, ← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.W) hAlgebraMapMembership).1]
    unfold entropyFiltration
    rw [hkerImpl]
  have hE0 : IsDeterminedBy (submoduleInProof_48 p (Ls α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => Ls β o)) := by
    rw [← hHdist_3]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5, h1]
  have hSubmoduleIdentity_54 : submoduleInProof_70.LocSetoidCondition (submoduleInProof_48 p (Ls α)) := quantitativeInProof_25 hSubmoduleRangeIdentity hE0
  have hAddLeLog : L2Filtration.PairingsCancelOnSteps (submoduleInProof_70.top w.W) (submoduleInProof_70.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W (submoduleInProof_48 p (Ls α))) :=
    (topEqMatrix w.toSubmoduleMaskElimMaskData submoduleInProof_70 (QuantitativeCondition.topInProof_2 (setoidKer_2 hLocIdentity_23)) (IsFixedByStabilizer.existsMvPolynomialAeval (submoduleMatrix_3 hLocIdentity_23) hSubmoduleIdentity_54)).1
  have hValueEqZero_15 : L2Filtration.PairingsCancelOnSteps (submoduleInProof_70.top w.W) (submoduleInProof_70.existsCharZeroIsAlgClosed w.W) (submoduleInProof_70.top w.W) := by
    have hon := LevelLift.subringInProof_29 (W := w.W) hSubmoduleRangeIdentity_2 (submoduleMatrix_3 aevalInProof_82.1)
    rw [← normAddLe] at hon
    exact topInProof_7 w.toSubmoduleMaskElimMaskData submoduleInProof_70 hon
  have realInProof_48 : L2Filtration.PairingsCancelOnSteps (submoduleInProof_70.top w.W) (submoduleInProof_70.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W (Ls α)) := by
    rw [hSubmoduleIdentity_53]
    exact topInProof_10 w.toSubmoduleMaskElimMaskData submoduleInProof_70 hAddLeLog hValueEqZero_15
  have ihInProof_2 := topInProof_6 w.toSubmoduleMaskElimMaskData submoduleInProof_70
  have hcancelImpl : entropyFiltration w.W (Ls α) ⊞₂ submoduleInProof_70.existsCharZeroIsAlgClosed w.W = entropyFiltration w.W (submoduleInProof_48 p (Ls α)) := by
    rw [hSubmoduleIdentity_53]
    exact ihInProof_2.xIdentity_4 hAddLeLog
  have hrR : L2Filtration.IsOpposite (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) (w.resInProof p (submoduleInProof_70.top w.W)) := by
    have h := resTop w.toSubmoduleMaskElimMaskData p submoduleInProof_70 1
    simp only [one_smul] at h
    exact h.symm
  have hByIdentity_117 : QuantitativeCondition w.toSubmoduleMaskElimMaskData (submoduleInProof_70.existsCharZeroIsAlgClosed w.W) := renamingConditionSubmodule submoduleInProof_70
  have hSubmoduleIdentity_47 : QuantitativeCondition w.toSubmoduleMaskElimMaskData (submoduleInProof_70.top w.W) := by rw [normAddLe]; exact setoidKer_2 aevalInProof_82.1
  have hSubmoduleIdentity_76 : submoduleInProof_70.existsCharZeroIsAlgClosed w.W ⊞₂ submoduleInProof_70.top w.W = 0 := LevelLift.topEqZero submoduleInProof_70
  obtain ⟨-, -, hredX⟩ := resEqMatrix w.toSubmoduleMaskElimMaskData p hByIdentity_117 hSubmoduleIdentity_47 ihInProof_2.symm hSubmoduleIdentity_76 realInProof_48.symm hrR
  have hResIdentity_14 : entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (Ls α)) =
      w.resInProof p (entropyFiltration w.W (Ls α)) ⊞₂ w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W) := by
    rw [← resIdentity_4 w.toSubmoduleMaskElimMaskData p hLocIdentity_23, ← hcancelImpl, hredX]
  have hRepIdentity_2 : CharZeroGeneralTypeCondition.top w.W ⊞₂ CharZeroGeneralTypeCondition.existsCharZeroIsAlgClosed w.W = 0 := by rw [boxMidIdentityEq]; exact LevelLift.topEqZero CharZeroGeneralTypeCondition
  have hTopIdentity_16 : QuantitativeCondition w.toSubmoduleMaskElimMaskData (CharZeroGeneralTypeCondition.top w.W) := by rw [eNNRealOfReal_9]; exact setoidKer_2 hXLeExp.1
  have hAevalDistinct : L2Filtration.IsOpposite (w.resInProof p (CharZeroGeneralTypeCondition.top w.W)) (w.resInProof p (CharZeroGeneralTypeCondition.existsCharZeroIsAlgClosed w.W)) := by
    have h := resTop w.toSubmoduleMaskElimMaskData p CharZeroGeneralTypeCondition 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, hTorsionPoints, -⟩ := resEqMatrix w.toSubmoduleMaskElimMaskData p hTopIdentity_16 (renamingConditionSubmodule CharZeroGeneralTypeCondition) (topInProof_6 w.toSubmoduleMaskElimMaskData CharZeroGeneralTypeCondition) hRepIdentity_2 hSpanUniv hAevalDistinct
  have coefficientNormInProof : rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - (sc.T ^ 5)⁻¹ ≤
      conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (w.resInProof p (entropyFiltration w.W (Ls α))) := by
    rw [← eNNRealOfReal_9, hTorsionPoints, eNNRealOfReal_9]
    exact powLeMatrix_15 K N hN Ls hL α
  obtain ⟨-, hMatrixIdentity_6, -⟩ := resEqMatrix w.toSubmoduleMaskElimMaskData p hByIdentity_117 hSubmoduleIdentity_47 ihInProof_2.symm hSubmoduleIdentity_76 hTopInProof_3.symm hrR
  have hMatrixIdentity_91 : conePairing (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α L₀))) (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) = 0 := by
    rw [hMatrixIdentity_6, matrixIdentity]
    exact hMatrixIdentity_9
  have hTBound_2 : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.hRealBound (le_self_pow₀ (by linarith [K.hRealBound]) (by norm_num))
  have hRealBound_5 : realInProof ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.hRealBound]) (by norm_num)
  have logInProof_153 : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ realInProof := (hCardBound_12 α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have sqrtLog_7 : radius (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) ≤ sc.T := by
    rw [resIdentity_13 w.toSubmoduleMaskElimMaskData p submoduleInProof_70, (matrixIdentity_21 (FamElimInrDepNilData.topInProof (W := w.A.res p.1.P) submoduleInProof_70)).1]
    have htop : submoduleInProof_70.top (w.A.res p.1.P) = entropyFiltration (w.A.res p.1.P) R := by unfold FamElimInrDepNilData.top entropyFiltration; rw [hSubmoduleRangeIdentity_2]
    have hsq : radius (submoduleInProof_70.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, radius_sq_entropyFiltration_eq_entropy aevalInProof_82.1, aevalInProof_82.H, Fintype.card_fin]
      exact logInProof_153
    have h0 := valueNonneg (submoduleInProof_70.top (w.A.res p.1.P))
    nlinarith
  have hlip := matrixLeDist (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α L₀)))
    (w.resInProof p (K.U.rationalPointEqOne N hN Ls))
  rw [matrixIdentity (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α L₀))), hMatrixIdentity_91] at hlip
  have hprodImpl : radius (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) *
      dist (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α L₀))) (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul sqrtLog_7 hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) := by
    rw [matrixIdentity]
    linarith
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have finCasesExacts : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hAIdentity : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have e5 : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have e4 : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [e5, e4]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [hResIdentity_14]
  calc rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - sc.T ^ (-4 : ℤ)
      ≤ (rangeIoi_2 1 (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [finCasesExacts, hAIdentity]; linarith
    _ ≤ conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (w.resInProof p (entropyFiltration w.W (Ls α))) +
          conePairing (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) (w.resInProof p (submoduleInProof_70.existsCharZeroIsAlgClosed w.W)) := add_le_add coefficientNormInProof hb
    _ ≤ _ := matrixBound _ _ _

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory
