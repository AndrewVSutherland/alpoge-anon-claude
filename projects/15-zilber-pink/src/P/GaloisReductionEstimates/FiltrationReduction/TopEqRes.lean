module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisReductionEstimates.FiltrationReduction.OnePointLeMax
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.InrApplyIntegrableOnIocTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topEqRes (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {T : ℝ} {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13]
    [Fintype carrierInProof_14] (X : MixedSampleSpace → expIdentity w.D N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14) (hNormLeT : IsUniformLocal fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T)
    (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T) (U : MixedSampleSpace → 𝓞 L) (hU : IsDeterminedBy U T₁) :
    ∃ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).resInProof (evalFinrankIdentity.top w.W) ⊞₂ (w.res p).resInProof (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) = 0 ∧
      ∀ u : 𝓞 L, IsUniformLocal (fun o => (w.submoduleSubfieldZMod 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).resInProof (entropyFiltration w.W T₁) ⊞₂ (w.res p).resInProof (entropyFiltration w.W fun o => (w.submoduleSubfieldZMod 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).resInProof (evalFinrankIdentity.top w.W) := by
  classical
  obtain ⟨evalFinrankIdentity, topInProof_63, -⟩ := IsUniformLocal.rangeIdentity hNormLeT (AbsSubLeExpectEqSumDivCardTheory.indepGt hNormLeT.1)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hT0Impl : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨evalFinrankIdentity, ?_, ?_, ?_⟩
  · rw [FamElimInrDepNilData.Is.top topInProof_63, radius_sq_entropyFiltration_eq_entropy hNormLeT.1]
    refine (ZeroFreeHalfPlane.logBound_3 hNormLeT.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (expIdentity w.D N × carrierInProof_13 × carrierInProof_14)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [hT0Impl]
    · have hNdImpl : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos hNpos _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (expIdentity w.D N × carrierInProof_13 × carrierInProof_14) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.cardIdentity_3]
        push_cast
        have e3Impl : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [e3Impl]
        have h1Impl : (0 : ℝ) ≤ (Fintype.card carrierInProof_14 : ℝ) := by positivity
        exact mul_le_mul hNdImpl (mul_le_mul cardInProof_129 cardInProof_131 h1Impl (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (expIdentity w.D N × carrierInProof_13 × carrierInProof_14)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toSubmoduleMaskElimMaskData.resInProof p (evalFinrankIdentity.top w.W) ⊞₂ w.toSubmoduleMaskElimMaskData.resInProof p (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) = 0
    rw [FrobeniusPrimeWitnesses.resEqTop, FrobeniusPrimeWitnesses.resIdentity_13, RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.topEqZero evalFinrankIdentity
  · intro u
    have hE : IsUniformLocal (pairVariables (fun o => (X o, T₀ o)) T₁) :=
      ExportDependsOnTheory.submoduleIndep hNormLeT (Equiv.prodAssoc (expIdentity w.D N) carrierInProof_13 carrierInProof_14).symm
    obtain ⟨hE0, coefficientNormInProof, hind⟩ := indepIff.1 hE
    let f : carrierInProof_14 → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : carrierInProof_14 → (expIdentity w.D N × carrierInProof_13) ≃ (expIdentity w.D N × carrierInProof_13) := fun t =>
      (Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) N (u * f t))).prodCongr (Equiv.refl carrierInProof_13)
    obtain ⟨hYLePow, hBallMembership_6⟩ := Indep.mvPolynomialDvdAeval hE0 hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.submoduleSubfieldZMod 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, PairMemDomUpperData.submoduleSubfieldZMod, expIdentity_3, hf o]
    rw [hY] at hYLePow hBallMembership_6
    refine ⟨hYLePow, ?_⟩
    show w.toSubmoduleMaskElimMaskData.resInProof p (entropyFiltration w.W T₁) ⊞₂ w.toSubmoduleMaskElimMaskData.resInProof p (entropyFiltration w.W fun o => (w.submoduleSubfieldZMod 1 X (fun o => u * U o) o, T₀ o)) =
      w.toSubmoduleMaskElimMaskData.resInProof p (evalFinrankIdentity.top w.W)
    rw [FrobeniusPrimeWitnesses.resIdentity_4 _ p coefficientNormInProof.1, FrobeniusPrimeWitnesses.resIdentity_4 _ p hYLePow.1, FamElimInrDepNilData.Is.top topInProof_63, FrobeniusPrimeWitnesses.resIdentity_4 _ p hNormLeT.1,
      ← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.res p.1.P) hBallMembership_6.symm).1]
    apply leAntisymmSetoidBoundEq
    · intro o o' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [PairMemDomUpperData.submoduleSubfieldZMod, expIdentity_3, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [PairMemDomUpperData.submoduleSubfieldZMod, expIdentity_3, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end ZeroFreeHalfPlane.Field.QuantitativeImpl.InrApplyIntegrableOnIocTheory
