module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MulLeTop5
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MulLeTop4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.GaloisPrimeEstimates.WitnessContexts.MemToListToNNReal
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mulLeTop_3 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q X)) (E.S.polynomialIdentity (E.spanUniv c q X)) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ entropyFiltration E.w.W (fun ω (i : ι) => D i ω))) (E.S.polynomialIdentity (E.spanUniv c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := PiCongrLeftOptionSubtypeNeTheory_2.mulLeTop (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := ProdAssocEvalAddMonoidHomTheory.mulLeTop_10 (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_42 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc hCardBound_12 htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb hCardBound_12 htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb hCardBound_12 htop hU
  have hJImpl : IsUniformLocal (fun ω (i : ι) => X i ω) :=
    (show IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω) (pairVariables (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).computableGt
  have singleInProof_50 : ∀ i, IsUniformLocal (X i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).1 hJImpl).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc singleInProof_50
  have initInProof_2 : ∀ {a : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m a qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  haveI := E.w.toExt.isDense
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hU).mono (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _)
  have hfy : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (fun ω (i : ι) => X i ω) (E.spanUniv b q X) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (X i) (initInProof_2 (hb i)) (hb i).2.2.2.2 (singleInProof_50 i)).mono (fun o o' h => congrFun h i)
  have hfx : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (fun ω (i : ι) => X i ω) (E.spanUniv c q X) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (X i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (singleInProof_50 i)).mono (fun o o' h => congrFun h i)
  have hy0 : conePairing (E.spanUniv b q X) (entropyFiltration E.w.W (fun ω (i : ι) => D i ω)) = 0 := (matrixIdentity_19 overIndep_2 hfy).2
  have hx0 : conePairing (E.spanUniv c q X) (entropyFiltration E.w.W (fun ω (i : ι) => D i ω)) = 0 := (matrixIdentity_19 overIndep_2 hfx).2
  set y := E.spanUniv b q X with hydef
  set x := E.spanUniv c q X with hxdef
  set F := entropyFiltration E.w.W (fun ω (i : ι) => D i ω) with hArgIdentity
  have hsq1 := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S y F
  have hsq2 := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S F x
  rw [hy0] at hsq1
  rw [matrixIdentity F x, hx0] at hsq2
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := hZ0.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he2Impl : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [he2Impl] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.polynomialIdentity (y ⊞₂ F)) (E.S.polynomialIdentity y ⊞₂ E.S.polynomialIdentity F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.polynomialIdentity (y ⊞₂ F)) (E.S.polynomialIdentity y ⊞₂ E.S.polynomialIdentity F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ conePairing (E.S.polynomialIdentity F) (E.S.polynomialIdentity x) := by
    nlinarith [sq_nonneg (dist (E.S.polynomialIdentity (F ⊞₂ x)) (E.S.polynomialIdentity F ⊞₂ E.S.polynomialIdentity x))]
  have hsh : dist (E.S.polynomialIdentity (y ⊞₂ F))
      (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans e₂
  have hw : radius (E.S.polynomialIdentity x) ≤ E.Z ^ (κ + 1) := by rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes]; exact e₃
  have hw0 : 0 ≤ radius (E.S.polynomialIdentity x) := dist_nonneg
  have i1Impl := matrixBound (E.S.polynomialIdentity x) (E.S.polynomialIdentity y) (E.S.polynomialIdentity F)
  have i2Impl := (abs_le.1 (matrixLeDist_2 (E.S.polynomialIdentity x) (E.S.polynomialIdentity y ⊞₂ E.S.polynomialIdentity F) (E.S.polynomialIdentity (y ⊞₂ F)))).2
  have i3Impl := (abs_le.1 (matrixLeDist_2 (E.S.polynomialIdentity x) (E.S.polynomialIdentity (y ⊞₂ F))
    (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at i2Impl
  rw [matrixIdentity (E.S.polynomialIdentity x), matrixIdentity (E.S.polynomialIdentity x), matrixIdentity (E.S.polynomialIdentity x)] at i1Impl
  rw [matrixIdentity (E.S.polynomialIdentity x), matrixIdentity (E.S.polynomialIdentity x)] at i2Impl i3Impl
  have hm1 : radius (E.S.polynomialIdentity x) * dist (E.S.polynomialIdentity (y ⊞₂ F)) (E.S.polynomialIdentity y ⊞₂ E.S.polynomialIdentity F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have hm2Impl : radius (E.S.polynomialIdentity x) * dist (E.S.polynomialIdentity (y ⊞₂ F))
      (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw hsh dist_nonneg (by positivity)
  have hZe : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have hPowEqPowAdd : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos hZ0 k)
  have hAlgebraicIndependentGt : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory

end

