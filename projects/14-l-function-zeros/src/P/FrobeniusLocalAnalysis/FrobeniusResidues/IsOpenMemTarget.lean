module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ResidualByPow
public import P.GaloisReductionEstimates.ResidueInvariance.PolynomialIdentityLeSubmonoidEnd
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionUpdateTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem isOpenMemTarget (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => v * E.w.submoduleInProof_5 1 (X y) o))))
          (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => v * E.w.submoduleInProof_5 1 (X y) o))))
          (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => (1 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨matrixInProof_11, hR⟩ := localResolutionDataNeZero_5 hH κ
  obtain ⟨mvPolynomialBound, hC⟩ := existsLocalResolutionDataRingHom (L := L)
  refine ⟨matrixInProof_11 + mvPolynomialBound + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1
    hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl v hv0Impl hv1 hDegIdentity_2
  have epInProof_3 : ∀ c' : ℕ, c' ≤ matrixInProof_11 + mvPolynomialBound + (k + 1) + 1 → E.SubringLamCondition c' := fun _ h => hE.mono h
  have hZBound_4 : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  obtain ⟨C, _, _, c₀, v₁, ul, gMemMvPolynomial, isUnitSubmoduleSubfield_2, hCardIdentity_11, evalEvalInProof_14, hinj, -, hneg, -, logMax_18⟩ :=
    hC E (epInProof_3 mvPolynomialBound (by omega)) τ τ rfl
  obtain ⟨C', _, _, tagInProof_10, v₁', updateInProof_21, hHinj_4, hHinj, hHinj_2, hSumEqDen, hinjImpl, -, hFderivEqBy, -, hHinj_3⟩ :=
    hC E (epInProof_3 mvPolynomialBound (by omega)) τ' τ' rfl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have hCastRingHomIdentity_2 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have elimSym_2 : ∀ (f : MvPolynomialSubringCondition L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.MatrixPosCardBitsData m (E.idealInclusion f) (q z) :=
    fun f z hf => E.idealInclusion_3 f hf hm1 hmn realInProof_34 (hAdm z)
  have hByIdentity_284 : E.NumberFieldCloseLogHeightSetupData m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, -, -, -, -, -, hKaehlerDifferentialIdentity, -, -, -, hLogBoundAlgebraicNumbers, hDF, -, -, -, hUpdateApply_3, -⟩ :=
    hR E (epInProof_3 matrixInProof_11 (by omega)) m i F (fun z => E.idealInclusion (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 realInProof_34 hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [intermediateFieldAdjoin_54]) hQ evalDerivative_2 hqz hByIdentity_284
      (fun z => elimSym_2 _ z (hbF _ (hle z).1)) (by simp only [intermediateFieldAdjoin_54]; exact elimSym_2 _ x (hbF i (by omega)))
      (by simp only [htx]; exact elimSym_2 _ y (hbF (i + 1) hi)) hJImpl (by simp) gMemMvPolynomial hCardIdentity_11 evalEvalInProof_14 hinj hneg logMax_18
  obtain ⟨G, -, -, -, -, -, hEvalEqZero_4, -, -, -, hUpdateApply, errInProof_15, -, -, -, hUpdateApply_2, -⟩ :=
    hR E (epInProof_3 matrixInProof_11 (by omega)) m j F' (fun z => E.idealInclusion (F' (t z).2)) x y Q q X τ' j₂ C' tagInProof_10 updateInProof_21 {τ' • v} hcard hm1
      realInProof_34 hmn hxy hj₂ subfieldInProof_128 (hCastRingHomIdentity_2 (j + 1) hj) (by simp only [htx]) (by simp only [intermediateFieldAdjoin_54]) hQ evalDerivative_2 hqz hByIdentity_284
      (fun z => elimSym_2 _ z (hCastRingHomIdentity_2 _ (hle z).2)) (by simp only [intermediateFieldAdjoin_54]; exact elimSym_2 _ x (hCastRingHomIdentity_2 j (by omega)))
      (by simp only [htx]; exact elimSym_2 _ y (hCastRingHomIdentity_2 (j + 1) hj)) hJImpl (by simp) hHinj_4 hHinj_2 hSumEqDen hinjImpl hFderivEqBy hHinj_3
  have differentiableOnEqExp : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (UltrafilterTendstoAtTopRepData.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have hTBound_2 : (100 : ℝ) ≤ E.sc.T := le_trans hZBound_4 (le_trans (le_self_pow₀ (by linarith) (by omega))
      (epInProof_3 (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have hLogIdentity_14 : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ coefficientNormInProof
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have hErrBound : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have hPowEqPowAdd : E.Z ^ (k + 1) ≤ E.sc.T := (epInProof_3 (k + 1) (by omega)).2.1
    have h9Impl : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have hzkImpl : 0 < E.Z ^ k := pow_pos hZ0 k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ hzkImpl]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := hPowEqPowAdd
      _ ≤ E.sc.T ^ 9 := h9Impl
  have hIsOpenEqIsOpenBall : D.curInProof = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have hMapRingHomIdentity : G.curInProof = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have hDivisorsImageNeCur_3 : ∀ v', D.divisorsImage.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.hFNotMem v'
    rw [← h, hDF, hKaehlerDifferentialIdentity]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, hElimBound, hx₁⟩ := hUpdateApply_3 v hDegIdentity_2
  have h1 := ResidueInvariance.NeZeroAlgebraicNumbersCurData.distBound_32 (D := D) v hDivisorsImageNeCur_3 (differentiableOnEqExp v hDegIdentity_2) c₀
    (by rw [hKaehlerDifferentialIdentity, hLogBoundAlgebraicNumbers, gMemMvPolynomial, _root_.smul_zero, map_zero]; exact hv0Impl) V₁ hV₁ hElimBound _ hx₁
  obtain ⟨V₂, hV₂, hMonoIdentity_19, hx₂⟩ := hUpdateApply_3 (ul c₀) (logMax_18 c₀)
  have h2 := ResidueInvariance.NeZeroAlgebraicNumbersCurData.distBound_32 (D := D) (ul c₀) (by rw [← hLogBoundAlgebraicNumbers]; exact D.off c₀)
    (differentiableOnEqExp _ (logMax_18 c₀)) c₀ (by rw [hLogBoundAlgebraicNumbers]) V₂ hV₂ hMonoIdentity_19 _ hx₂
  rw [gMemMvPolynomial, (show (E.w.submoduleSubfieldZMod 1 (X x) fun o => (0 : 𝓞 L) * E.w.submoduleInProof_5 1 (X y) o) = X x by
    funext o j; simp [expIdentity_3, expIdentity_2]), Function.update_eq_self] at h2
  have hDivisorsImageNeCur_2 : ∀ v', G.divisorsImage.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.hFNotMem v'
    rw [← h, errInProof_15, hEvalEqZero_4]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, hCur_7, hx₃⟩ := hUpdateApply_2 v hDegIdentity_2
  have h3 := ResidueInvariance.NeZeroAlgebraicNumbersCurData.distBound_32 (D := G) v hDivisorsImageNeCur_2 (differentiableOnEqExp v hDegIdentity_2) v₁'
    (by rw [hEvalEqZero_4, hUpdateApply, hHinj, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ hCur_7 _ hx₃
  obtain ⟨V₄, hCur_5, hCur_6, hSubalgebraEqLeTrans_4⟩ := hUpdateApply_2 (updateInProof_21 v₁') (hHinj_3 v₁')
  have h4 := ResidueInvariance.NeZeroAlgebraicNumbersCurData.distBound_32 (D := G) (updateInProof_21 v₁') (by rw [← hUpdateApply]; exact G.off v₁')
    (differentiableOnEqExp _ (hHinj_3 v₁')) v₁' (by rw [hUpdateApply]) V₄ hCur_5 hCur_6 _ hSubalgebraEqLeTrans_4
  rw [hHinj] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.submonoidEndRes.ringHomBound (D.mvPolynomialEqAeval c₀)) _
      _ ≤ D.curInProof + D.curInProof := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [hIsOpenEqIsOpenBall]; exact hErrBound
  · calc _ ≤ _ := dist_triangle _ (G.submonoidEndRes.ringHomBound (G.mvPolynomialEqAeval v₁')) _
      _ ≤ G.curInProof + G.curInProof := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [hMapRingHomIdentity]; exact hErrBound

end ArtinLSeries.LocalResolutionData.MulSemiringActionUpdateTheory

end
