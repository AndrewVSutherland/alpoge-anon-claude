module
public import P.GaloisPrimeEstimates.ResidueVariableParts.ExpIdentityTopBound
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisReductionEstimates.LiftingModels.PowLtCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.AddLeCard
public import P.GaloisReductionEstimates.LiftingModels.ElimInr
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentity2
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.FrobNatCastEqNatCastIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

theorem decInProof {Γ Δ : Type} {Y : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    IsDeterminedBy Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem submoduleHA {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : MixedSampleSpace → A} {Y : MixedSampleSpace → B} {Z : MixedSampleSpace → C}
    (h : IsUniformLocal (pairVariables (pairVariables X Y) Z)) : IsUniformLocal (pairVariables (pairVariables X Z) Y) :=
  ExportDependsOnTheory.submoduleIndep h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.FrobNatCastEqNatCastIffTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field
open ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqSumEmptyTheory ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.FrobNatCastEqNatCastIffTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityEqW (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IntegralIdentityLogCondition N), (∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) →
    ∀ Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α), IsUniformLocal (fun o α => Ls α o) →
    ∀ {Δ : Type} (W : MixedSampleSpace → Δ), Loc W →
      Indep (submoduleInProof_48 p (Ls α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => Ls α o)) →
    ∃ L₀ : MixedSampleSpace → expIdentity w.D (N α₀), IsUniformLocal L₀ ∧ submoduleInProof_48 p L₀ = submoduleInProof_48 p (Ls α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => Ls α o)) ∧
      dist (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α₀ L₀))) (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, hcmImpl⟩ := existsValuationSubringNeZero hH
  refine ⟨max cm 1, fun c hc cF w sc g realInProof σ p κ _ _ K α₀ N _ hN hCardBound_12 Ls hBaseChangeIdentity_2 Δ W hW hE => ?_⟩
  have mv := hcmImpl c (le_trans (le_max_left _ _) hc) cF w sc g realInProof σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.logLe]
  obtain ⟨N₁, ρ, hsN, hSDivisibility_2, hSStrictBound_2, hOneBound_42, hM0Impl, hUpdate_7, hNatAbs, maxInProof_119, hUpdate_8, hUpdate_10, hUpdate_6, hUpdate_9, hUpdate_11, hUpdate_13, hls, hExpIdentity_14⟩ :=
    powLtCard K (le_trans (le_max_right _ _) hc) (hCardBound_12 α₀) hY
  haveI : NeZero N₁ := ⟨maxInProof_119.1⟩
  haveI : NeZero ρ := ⟨hUpdate_8.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨hUpdate_10.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 hUpdate_7⟩
  haveI reflInProof_9 : ∀ α, NeZero (Function.update N α₀ N₁ α) := neZeroUpdate N α₀ N₁
  have hS0 : ∀ α, K.CardLogCondition (N α) := fun α => K.inlInrOneLeIffNeZero (hCardBound_12 α)
  have hS1 : ∀ α, K.CardLogCondition (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact maxInProof_119
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.IntegralIdentityLogCondition (Function.update N α₀ N₁) := K.inlInrLeSelfPow hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := zModGt_3 α₀ hBaseChangeIdentity_2
  obtain ⟨hValueNonneg_33, hOu, coeEvalRingHom⟩ := indepIff.1 hsplit
  obtain ⟨R₁, hEInProof_8, hExpIdentity_115⟩ := isRatLeSqrt (expIdentity w.D (N₁ / K.Γ ^ 2)) hBaseChangeIdentity_2.1
  have hIndepIdentity_60 : Indep R₁ (pairVariables (Ls α₀) (elimInr_4 Ls α₀)) :=
    hExpIdentity_115.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (decInProof (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := hIndepIdentity_60.elimInProof coeEvalRingHom
  have hIndepIdentity_86 : Indep (Ls α₀) R₁ :=
    (hIndepIdentity_60.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective _ _)).symm
  have hIndepIdentity_54 : Indep (pairVariables (Ls α₀) R₁) (elimInr_4 Ls α₀) :=
    hasc.1.mono (decInProof (fun t => (t.2, t.1)) fun _ => rfl) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  set X₁ : MixedSampleSpace → expIdentity w.D N₁ := fun ω => expIdentity_37 (K.Γ ^ 2) (N₁ := N₁) (Ls α₀ ω) (R₁ ω) with hX₁
  set AevalMatrixCondition : MixedSampleSpace → expIdentity w.D (N α₀ / K.Γ ^ 2) := fun ω => expIdentity_36 (K.Γ ^ 2) (N₁ := N₁) (Ls α₀ ω) (R₁ ω) with hInrEqElim
  obtain ⟨hUpdate_12, hUpdate_15⟩ := expIdentityGt_11 hsN hSDivisibility_2 hValueNonneg_33 hEInProof_8 hIndepIdentity_86 hIndepIdentity_54
  set T1 := submoduleExpIdentity_23 Ls α₀ X₁ with coefficientNormInProof
  have hUpdate_4 : IsUniformLocal fun o => ((fun α => T1 α o), AevalMatrixCondition o) :=
    haveIInProof_7 Ls α₀ (indepIff.2 ⟨hUpdate_12, hOu, hUpdate_15⟩)
  have hIsUnitEqMapNeZeroIff : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.hPowIdentity_2
    have hk1Impl : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (ringHomMembership p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [quantitativeInProof]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [hk1Impl, hP0]
  have hZModIdentity_18 : eventProbability (fun o => w.submoduleInProof_5 1 (Ls α₀) o ≠ w.submoduleInProof_5 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 AevalMatrixCondition o) ≤
      sc.τ / 4 := by
    have e := updateSelfGt (w.linearIndependentMemSubmodule 1) Ls α₀ X₁
    have hp := expIdentityLeCard_3 (w.linearIndependentMemSubmodule 1) hsN hSDivisibility_2 hValueNonneg_33 hEInProof_8 hIndepIdentity_86
    refine le_trans (le_of_eq ?_) (hp.trans hUpdate_11)
    congr 1
    funext o
    rw [show w.submoduleInProof_5 1 (T1 α₀) o = lieLeNorm (w.linearIndependentMemSubmodule 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 Ls
    (fun α h => (difNegCastHeq Ls α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) AevalMatrixCondition hUpdate_10 (by rw [Function.update_self]; exact hUpdate_6)
    hUpdate_4 hBaseChangeIdentity_2 _ hIsUnitEqMapNeZeroIff hls hZModIdentity_18
  obtain ⟨π, hAlgebraicNumbersEqIntermediate, hWfDvdMonoidExistsIrreducibleFactor, hAlgebraMapShort⟩ := subEqSubmoduleSystem_2 w.toSubmoduleMaskElimMaskData w.algebraMapInProof_5.short w.algebraMapInProof_5.hM0Pos w.algebraMapInProof_5.hAlgebraMapBound_2 p
    (by simpa [quantitativeInProof] using K.hAlgebraMapStrictBound_2)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.hPowIdentity_2
    have hk1Impl : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := hAlgebraMapShort (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have hLocIdentity_33 : Loc (pairVariables W (pairVariables (fun o α => Ls α o) R₁)) := hW.evalEqZero (hBaseChangeIdentity_2.1.evalEqZero hEInProof_8.1)
  obtain ⟨BijectiveFderivCondition, hExpIdentity_114, hExpIdentity_116⟩ := isRatLeSqrt (expIdentity w.D ρ × expIdentity w.D (N α₀ / K.Γ ^ 2)) hLocIdentity_33
  set R : MixedSampleSpace → expIdentity w.D ρ := fun ω => (BijectiveFderivCondition ω).1 with hR
  set Z' : MixedSampleSpace → expIdentity w.D (N α₀ / K.Γ ^ 2) := fun ω => (BijectiveFderivCondition ω).2 with hZ'
  have hUpdate : IsUniformLocal (pairVariables R Z') := hExpIdentity_114
  obtain ⟨aevalInProof_82, hIndepZMod, hIndepIff_39⟩ := indepIff.1 hUpdate
  have hIndepIdentity_45 : Indep R (pairVariables W (pairVariables (fun o α => Ls α o) R₁)) :=
    hExpIdentity_116.mono (decInProof (fun t => t.1) fun _ => rfl) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hIndepIdentity_52 : Indep (pairVariables (pairVariables W (pairVariables (fun o α => Ls α o) R₁)) R) Z' :=
    ((show Indep (pairVariables W (pairVariables (fun o α => Ls α o) R₁)) (pairVariables R Z') from hExpIdentity_116.symm).elimInProof hIndepIff_39).1
  set X₂ : MixedSampleSpace → expIdentity w.D N₁ := fun ω => expIdentity_3 (w.linearIndependentMemSubmodule 1) (X₁ ω) (π * lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω)) with hX₂
  have hIndepEqMono_14 : Indep X₁ (elimInr_4 Ls α₀) := hUpdate_15.mono (ExportDependsOnTheory.submoduleInjective _ _) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hAevalEqZero_3 : IsUniformLocal (pairVariables X₁ (elimInr_4 Ls α₀)) := indepIff.2 ⟨ExportDependsOnTheory.submoduleSubmoduleHA hUpdate_12, hOu, hIndepEqMono_14⟩
  have hQR : Indep (pairVariables X₁ (elimInr_4 Ls α₀)) R :=
    (hIndepIdentity_45.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (decInProof (fun b => (expIdentity_37 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have hElimInrIdentity_3 : IsUniformLocal (pairVariables X₂ (elimInr_4 Ls α₀)) :=
    (Indep.mvPolynomialDvdAeval hAevalEqZero_3 hQR fun r => Equiv.prodCongr
      (Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₁ (π * lieLeNorm (w.linearIndependentMemSubmodule 1) r))) (Equiv.refl _)).1
  have hUpdate_2 : IsUniformLocal fun o => ((fun α => T1 α o), R o) :=
    haveIInProof_7 Ls α₀ (submoduleHA (indepIff.2 ⟨hAevalEqZero_3, aevalInProof_82, hQR⟩))
  set T2Impl := submoduleExpIdentity_23 Ls α₀ X₂ with hT2Impl
  have hHaveIIdentity : IsUniformLocal fun o α => T2Impl α o := haveIInProof_8 Ls α₀ hElimInrIdentity_3
  have hQuantitative : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 hAlgebraicNumbersEqIntermediate]
    exact zero_pow p.1.P.2.ne_zero
  have hLogEqBy_130 : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) hExpIdentity_14
    have : NumberField.house (π : L) ≤ w.algebraMapInProof * (quantitativeInProof p : ℕ) := by simpa [quantitativeInProof] using hWfDvdMonoidExistsIrreducibleFactor
    linarith
  have hAlgebraMapLeT : 0 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hB : ∀ ω j, |(((w.linearIndependentMemSubmodule 1).repr (π * lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.algebraMapInProof * ((w.algebraMapInProof * (quantitativeInProof p : ℕ)) * (w.algebraMapInProof * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.algebraMapInProof_5.house 1 (π * lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω))).1 j
    have h2 : NumberField.house (((π * lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := PairMemDomUpperData.numberFieldLeAlgebraMap w 1 (R ω)
    have hPMembership : NumberField.house (π : L) ≤ w.algebraMapInProof * (quantitativeInProof p : ℕ) := by simpa [quantitativeInProof] using hWfDvdMonoidExistsIrreducibleFactor
    have h4 : NumberField.house (π : L) * NumberField.house ((lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω) : 𝓞 L) : L) ≤
        (w.algebraMapInProof * (quantitativeInProof p : ℕ)) * (w.algebraMapInProof * Fintype.card w.D * ρ) :=
      mul_le_mul hPMembership h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.algebraMapInProof * NumberField.house (((π * lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) hAlgebraMapLeT
  have hIndepIdentity_100 : Indep X₁ fun ω => π * lieLeNorm (w.linearIndependentMemSubmodule 1) (R ω) :=
    hIndepIdentity_45.symm.mono (decInProof (fun b => expIdentity_37 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (decInProof (fun r => π * lieLeNorm (w.linearIndependentMemSubmodule 1) r) fun _ => rfl)
  have hMulIdentity_37 : eventProbability (fun o => w.submoduleInProof_5 1 (T2Impl α₀) o ≠ w.submoduleInProof_5 1 (T1 α₀) o + π * w.submoduleInProof_5 1 R o) ≤ sc.τ / 4 := by
    have e1 := updateSelfGt (w.linearIndependentMemSubmodule 1) Ls α₀ X₁
    have e2 := updateSelfGt (w.linearIndependentMemSubmodule 1) Ls α₀ X₂
    have hp := TEqSumEmptyTheory.addLeCard_2 (w.linearIndependentMemSubmodule 1) (ExportDependsOnTheory.submoduleSubmoduleHA hUpdate_12) hIndepIdentity_100 hB
    refine le_trans (le_of_eq ?_) (hp.trans hUpdate_13)
    congr 1
    funext o
    rw [show w.submoduleInProof_5 1 (T1 α₀) o = lieLeNorm (w.linearIndependentMemSubmodule 1) (X₁ o) from congrFun e1 o,
      show w.submoduleInProof_5 1 (T2Impl α₀) o = lieLeNorm (w.linearIndependentMemSubmodule 1) (X₂ o) from congrFun e2 o]
  have dBImpl := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 T2Impl
    (fun α h => (difNegCastHeq Ls α₀ X₂ h).trans (difNegCastHeq Ls α₀ X₁ h).symm) ρ R hUpdate_8
    (by rw [Function.update_self]; exact hUpdate_9) hUpdate_2 hHaveIIdentity π hQuantitative hLogEqBy_130 hMulIdentity_37
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((Ls α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (expIdentityIdentity_6 hsN hSDivisibility_2 _ _ j)
  set L₀ : MixedSampleSpace → expIdentity w.D (N α₀) := fun ω => expIdentity_70 (w.linearIndependentMemSubmodule 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with hnGe
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => Ls α ω), Ls α₀ ω, X₁ ω)) :=
    hExpIdentity_116.mono (decInProof (fun t => (t.1, t.2)) fun _ => rfl)
      (decInProof (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        expIdentity_37 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨hIndepIff_6, hHdist⟩ := expIdentityGt_13 p.1.ι (w.linearIndependentMemSubmodule 1) hπ' hNM hSDivisibility_2 hSStrictBound_2 hValueNonneg_33 hX hUpdate hE.2.1 hi hE
  have hIndepIdentity_24 : IsUniformLocal (pairVariables L₀ (elimInr_4 Ls α₀)) :=
    indepIff.2 ⟨hIndepIff_6, hOu, hHdist.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 W _)⟩
  have hNormLeExp := updateGt_2 Ls α₀ hIndepIdentity_24
  have hIndepIdentity_56 : Indep (pairVariables X₂ (elimInr_4 Ls α₀)) Z' :=
    hIndepIdentity_52.mono (decInProof (fun v => (expIdentity_3 (w.linearIndependentMemSubmodule 1) (expIdentity_37 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * lieLeNorm (w.linearIndependentMemSubmodule 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hUpdate_3 : IsUniformLocal fun o => ((fun α => T2Impl α o), Z' o) :=
    haveIInProof_7 Ls α₀ (submoduleHA (indepIff.2 ⟨hElimInrIdentity_3, hIndepZMod, hIndepIdentity_56⟩))
  have hCircleIntegrableEqBy : Indep Z' fun ω => (X₁ ω, R ω) :=
    (hIndepIdentity_52.mono (decInProof (fun v => (expIdentity_37 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (ExportDependsOnTheory.submoduleInjectiveSubmodule _)).symm
  have hCEqBy : eventProbability (fun o => w.submoduleInProof_5 1 (Function.update Ls α₀ L₀ α₀) o ≠
      w.submoduleInProof_5 1 (T2Impl α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.submoduleInProof_5 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := updateSelfGt (w.linearIndependentMemSubmodule 1) Ls α₀ X₂
    have hp := expIdentityLeCard_9 (w.linearIndependentMemSubmodule 1) π hNM hSDivisibility_2 hIndepZMod hCircleIntegrableEqBy
    refine le_trans (le_of_eq ?_) (hp.trans hUpdate_11)
    congr 1
    funext o
    rw [Function.update_self, show w.submoduleInProof_5 1 (T2Impl α₀) o = lieLeNorm (w.linearIndependentMemSubmodule 1) (X₂ o) from congrFun e2 o]
  have modularFormDiscriminant_2 := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T2Impl (Function.update Ls α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (difNegCastHeq Ls α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' hUpdate_10
    (by rw [Function.update_self]; exact hUpdate_6) hUpdate_3 hNormLeExp _ hIsUnitEqMapNeZeroIff hls hCEqBy
  refine ⟨L₀, hIndepIff_6, ?_, hHdist, ?_⟩
  · funext o
    exact expIdentityIdentity_5 p.1.ι (w.linearIndependentMemSubmodule 1) hπ' hNM hSDivisibility_2 (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α₀ L₀)))
      (w.resInProof p (K.U.rationalPointEqOne (Function.update N α₀ N₁) hA1 T2Impl)) (w.resInProof p (K.U.rationalPointEqOne N hN Ls))
    have t2 := dist_triangle (w.resInProof p (K.U.rationalPointEqOne (Function.update N α₀ N₁) hA1 T2Impl))
      (w.resInProof p (K.U.rationalPointEqOne (Function.update N α₀ N₁) hA1 T1)) (w.resInProof p (K.U.rationalPointEqOne N hN Ls))
    rw [dist_comm] at dA
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
