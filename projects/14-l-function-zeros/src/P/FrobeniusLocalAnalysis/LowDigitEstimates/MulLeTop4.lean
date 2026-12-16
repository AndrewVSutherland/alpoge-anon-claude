module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.BasisReprSumSelf

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.ProdAssocEvalAddMonoidHomTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mulLeTop_10 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.spanUniv b q X ⊞₂ entropyFiltration E.w.W (fun ω (i : ι) => D i ω))
        (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          entropyFiltration E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr hSubalgebraIdentity_5 hPosIdentity evalAddMonoidHomInProof hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hZc
  have hc : 1 ≤ E.matrixInProof_11 := by omega
  have hXD : IsUniformLocal (pairVariables (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := ExportDependsOnTheory.submoduleIndep hU (Equiv.prodAssoc _ _ _).symm
    exact ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o (i : ι) => H i o) h2
  have hEvalAddMonoidHom : ∀ i, IsUniformLocal (pairVariables (X i) (D i)) := fun i => by
    have hb := cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun i => expIdentity E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => expIdentity E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp hXD hb
  have hX' : ∀ i, IsUniformLocal (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    ReprSumSelfPowLeTheory.posGt_3 (hEvalAddMonoidHom i)
  have hH : ArithmeticProofFramework.ResidueGeometry.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [IsUniformLocal.H (ExportDependsOnTheory.submoduleHASubmodule hXD)]
    have hcard : (Fintype.card (ι → expIdentity E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, ZeroFreeHalfPlane.Field.expIdentity]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.mBound
      exact_mod_cast this
    have hLogLeS : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have hLogEqMulNonneg_4 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have hAevalEqPow : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [LocalResolutionData.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) hAevalEqPow
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 hLogEqMulNonneg_4 h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ hZ1 (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hInrGt_2 : ∀ i, eventProbability (fun o => E.w.submoduleInProof_5 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (X i) o + (fun (i : ι) (z : ι → expIdentity E.w.D (E.P ^ r)) =>
        -(ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : ArithmeticProofFramework.ResidueGeometry.Indep (X i) (fun ω => -(ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (D i ω))) :=
      (indepIff.1 (hEvalAddMonoidHom i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.linearIndependentMemSubmodule 1).repr (-(ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, ReprSumSelfPowLeTheory.reprIdentity_16]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqSumEmptyTheory.addLeCard_2 (E.w.linearIndependentMemSubmodule 1)
      (ExportDependsOnTheory.submoduleSubmoduleHA (hEvalAddMonoidHom i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (ReprSumSelfPowLeTheory.cardBound_48 E (hPosIdentity i) hc hZT))
    congr 1
    funext ω
    simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, one_mul, ReprSumSelfPowLeTheory.zModEqExpIdentity (E.w.linearIndependentMemSubmodule 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ hZ1 (by omega : κ ≤ κ + k + 6)) hZc)
  have key := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_15 E.ℛ hν hc
    (fun i => ⟨(hSubalgebraIdentity_5 i).1, (hSubalgebraIdentity_5 i).2.1, E.g, E.logBound, E.hMulLeB, (hSubalgebraIdentity_5 i).2.2.2.1⟩)
    (fun i => (hSubalgebraIdentity_5 i).2.2.2.2) (fun i => (hSubalgebraIdentity_5 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z i))) hInrGt_2
  unfold LocalResolutionData.spanUniv
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.logBound
  have hZ0 : 0 ≤ E.Z := by linarith
  have ncardInProof_5 : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixInProof_11 := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowEqPowAdd : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end ArtinLSeries.LocalResolutionData.ProdAssocEvalAddMonoidHomTheory

end
