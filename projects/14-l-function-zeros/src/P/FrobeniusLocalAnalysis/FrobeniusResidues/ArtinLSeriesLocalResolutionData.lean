module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ShiftGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AddBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpLeMul

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field
open ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.SubOneLtFloorTEqTheory ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev ArtinLSeriesLocalResolutionData {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def elimInProof_113 {ι : Type} (q : ι → ℕ) (x y : ι) : ArtinLSeriesLocalResolutionData x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance instNeZeroElim_4 {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : ArtinLSeriesLocalResolutionData x y ⊕ Unit) :
    NeZero (elimInProof_113 q x y γ) := by
  cases γ <;> simp only [elimInProof_113, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def artinLSeriesLocalResolutionData_5 {ι : Type} [DecidableEq ι] (a : ι → MeasurableBddAboveCarrier L) (x y : ι) : ι → MeasurableBddAboveCarrier L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem localResolutionDataNeZero_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → MvPolynomialSubringCondition L) (a : ι → MeasurableBddAboveCarrier L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.intermediateFieldAlgebraicClosure →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.idealInclusion (F (i₀ + 1)) → a y = E.idealInclusion (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.NumberFieldCloseLogHeightSetupData m 0 Q →
      (∀ z, E.MatrixPosCardBitsData m (a z) (q z)) → E.MatrixPosCardBitsData m (a y) (q x) → E.MatrixPosCardBitsData m (a x) (q y) → E.LocalResolutionDataCondition X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : ResidueInvariance.NeZeroAlgebraicNumbersCurData E.w (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g E.matrixInProof_11 (ArtinLSeriesLocalResolutionData x y) (∀ z : ArtinLSeriesLocalResolutionData x y, expIdentity E.w.D (q z.1))
          (expIdentity E.w.D (q y)) (q x) (elimInProof_113 q x y) C E.S,
        D.divisorsImage.X = X x ∧ D.Y = X y ∧ D.divisorsImage.T₀ = (fun o (z : ArtinLSeriesLocalResolutionData x y) => X z.1 o) ∧ D.divisorsImage.T₁ = X y ∧
        D.divisorsImage.matrixInProof_19 = E.g.β ∧ D.divisorsImage.τ = τ ∧ D.lo = E.expInProof_12 j₁ ∧ D.hi = E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.rangeIoiDivisorsImage = rangeIoi_6 m (E.idealInclusion (F (i₀ + 1))) ∧
        D.divisorsImageInr = rangeIoi_6 m (E.idealInclusion (F i₀)) ∧
        D.gMemIdeal = rangeIoi_6 m (a x) + ∑ z : ArtinLSeriesLocalResolutionData x y, rangeIoi_6 m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.CondSuccCondition u (E.spanUniv a q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)))) ∧
        D.FinrankNatDegreeCondition (E.spanUniv (artinLSeriesLocalResolutionData_5 a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, hLtInProof_13⟩ := ArtinLSeries.ResidueInvariance.existsNeZeroAlgebraicNumbers_2 hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E epInProof_3 ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 realInProof_34 hmn hxy hj hF monicInProof_34 hax hay hPowEqRpowPosOfPos_3 evalDerivative_2
    hqz hCardBound_12 elimSym_2 depthInProof_26 hfxy hJImpl hFs gMemMvPolynomial hCardIdentity_11 evalEvalInProof_14 hinj hneg logMax_18
  obtain ⟨hcR, hZc, -⟩ := epInProof_3
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hCardEqBy_30 : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ hZ1 hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using hCardEqBy_30 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (cardBound_19 E).trans hZT
  have hCardEqBy_80 : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (hCardEqBy_30 κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (cardBound_19 E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := hCardEqBy_30 _ (by omega)
  have hn' : (UltrafilterTendstoAtTopRepData.depth E.sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn
  have hMonoIdentity_3 : E.w.RpowNonnegCondition E.matrixInProof_11 (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g := E.logBound
  have hMatrixEqLeTrans_4 : 2 ≤ E.matrixInProof_11 := by omega
  have hMatrixIdentity_231 : c₂ ≤ E.matrixInProof_11 := by omega
  have hAddBound_15 : 1 ≤ E.g.β := (one_le_pow₀ coefficientNormInProof).trans E.logBound.1.2.2.2.1
  have filterInProof_54 : 0 < E.g.β := by linarith
  have hBaseIdentity_4 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hLoBound_3 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := E.logBound.1.2.2.2.2.1
  have hOneLeLo : 1 ≤ E.sc.lo := (one_le_pow₀ hBaseIdentity_4).trans hLoBound_3
  have hOneBound_29 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.hPowBound_9
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold LocalResolutionData.Υ LocalResolutionData.P; push_cast; rfl
    rw [hc]
    nlinarith
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ E.Υ := hOneLeLo.trans hOneBound_29
  have hPowEqPowLePowRight_11 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ (E.Υ : ℝ) ^ 2 := hLoBound_3.trans (hOneBound_29.trans (by nlinarith))
  have hY0Impl := valueNonneg_42 E
  have hMaxIdentity_11 : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ Q :=
    (mul_le_mul_of_nonneg_left hPowEqPowLePowRight_11 (pow_nonneg hY0Impl _)).trans hCardBound_12.1
  have hqQ : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, evalDerivative_2]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeIffNeZeroIdentity)
    · rw [hqz z hz]
  have heightLeFinrank : ∀ z, (UltrafilterTendstoAtTopRepData.depth E.sc m).Y ^ (UltrafilterTendstoAtTopRepData.depth E.sc m).n * (E.g.β * (UltrafilterTendstoAtTopRepData.depth E.sc m).T) ^ E.matrixInProof_11 ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (UltrafilterTendstoAtTopRepData.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨hMaxIdentity_11.trans (hqQ z), (elimSym_2 z).2.2.2.2.2⟩
  have hPowIdentity_167 : E.sc.T ^ E.matrixInProof_11 ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hAddBound_15) _).trans hPowEqPowLePowRight_11
  have hN : (q y : ℝ) * (UltrafilterTendstoAtTopRepData.depth E.sc m).T ^ E.matrixInProof_11 ≤ q x := by
    rw [hqz y hxy.symm, evalDerivative_2]; push_cast
    exact mul_le_mul_of_nonneg_left hPowIdentity_167 (Nat.cast_nonneg _)
  have hdiscInProof_2 : ∀ z, MeasurableBddAboveCarrier.subringInProof_3 E.g (UltrafilterTendstoAtTopRepData.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (elimSym_2 z).2.2.2.1
  have hExpIdentity_105 : ∀ j : ℕ, E.g.β ≤ E.expInProof_12 j := unfoldLocalResolutionDataLe E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact idealInclusionBound_4 E hj hF k μ
  have hMatrixBound : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (UltrafilterTendstoAtTopRepData.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := idealInclusionEqOne E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self filterInProof_54.le (one_le_pow₀ coefficientNormInProof), (hExpIdentity_105 j₁).trans (expBound_154 E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact idealInclusionIdentity_23 E hF h
  have cardInProof_138 : (Fintype.card (ExpIdentityAlgebraicNumbersCarrier E.w q x y) : ℝ) ≤ Real.exp (UltrafilterTendstoAtTopRepData.depth E.sc m).T :=
    cardLeExp_8 E hCardBound_12 hqz hι (hCardEqBy_30 _ (by omega))
  have cardExpIdentity : (Fintype.card (expIdentity E.w.D (q y)) : ℝ) ≤ Real.exp (UltrafilterTendstoAtTopRepData.depth E.sc m).T :=
    cardLeExp_3 (elimSym_2 y).2.2.2.2.2
  let divisorsImage := expIdentity_140 E.w (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g E.matrixInProof_11 q X x y hxy a τ E.g.β hMonoIdentity_3 hMatrixEqLeTrans_4 hcard hdiscInProof_2 le_rfl
    (le_mul_of_one_le_right filterInProof_54.le (one_le_pow₀ coefficientNormInProof)) hint hMatrixBound heq hJImpl cardInProof_138 cardExpIdentity heightLeFinrank hN
  have hLoNonneg_2 : 0 < E.expInProof_12 j₁ := by linarith [hExpIdentity_105 j₁]
  have hLoLeHi_2 : E.expInProof_12 j₁ ≤ E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 :=
    le_mul_of_one_le_right hLoNonneg_2.le (Real.one_le_exp (valuePos_133 E).1.le)
  have hhi : E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 ≤ E.g.β * (UltrafilterTendstoAtTopRepData.depth E.sc m).T ^ 2 := lamBound_5 E hj hZT
  have hIcoInclusion : divisorsImage.AddMonoidAlgebraCondition (E.expInProof_12 j₁) (E.expInProof_12 j₁ * Real.exp E.localResolutionData_2) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact expBound_154 E (idealInclusionEqOne E hj hF h).1
  have submoduleMatrix_8 : (2 : ℝ) ≤ Fintype.card C := by
    have hcomapImpl : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have infinitePlaceInProof_41 : E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 / E.expInProof_12 j₁ ≤
      Fintype.card C * (1 - 1 / (UltrafilterTendstoAtTopRepData.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ hLoNonneg_2.ne']
    exact expLeMul_6 E submoduleMatrix_8
  have hPowEqBy_538 : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have hLe_77 : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := by
      have hPowPosIdentity_2 := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have h8Impl : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ hAddBound_15 (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul h8Impl hb filterInProof_54.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
    rw [hqz y hxy.symm, evalDerivative_2]; push_cast
    exact mul_le_mul_of_nonneg_left (hLe_77.trans hPowEqPowLePowRight_11) (Nat.cast_nonneg _)
  obtain ⟨D, hLogBoundAlgebraicNumbers_3, hDF, hMulEqBy, hAddEqBy_2, hLogBoundAlgebraicNumbers_2, hLogBoundAlgebraicNumbers⟩ := hLtInProof_13 E.matrixInProof_11 hMatrixIdentity_231 E.w (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g hMonoIdentity_3
    (TopGoodCutEqnData x y) (ExpIdentityAlgebraicNumbersCarrier E.w q x y) (expIdentity E.w.D (q y)) (q x) (rowIdealSpan q x y) divisorsImage Fs hFs E.cp E.p E.S
    (E.expInProof_12 j₁) (E.expInProof_12 j₁ * Real.exp E.localResolutionData_2) (hExpIdentity_105 j₁) hLoLeHi_2 hhi hIcoInclusion C infinitePlaceInProof_41 c₀ ul gMemMvPolynomial hCardIdentity_11 evalEvalInProof_14 hinj
    hneg logMax_18
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, hMulEqBy, hAddEqBy_2, hLogBoundAlgebraicNumbers_2, hLogBoundAlgebraicNumbers, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLogBoundAlgebraicNumbers_3]; rfl
  · show D.divisorsImage.U (.inr ()) = X y
    rw [hLogBoundAlgebraicNumbers_3]; rfl
  · rw [hLogBoundAlgebraicNumbers_3]; rfl
  · rw [hLogBoundAlgebraicNumbers_3]; rfl
  · rw [hLogBoundAlgebraicNumbers_3]; rfl
  · rw [hLogBoundAlgebraicNumbers_3]; rfl
  · unfold ResidueInvariance.NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage
    rw [hLogBoundAlgebraicNumbers_3, hn', ← hax]
    rfl
  · unfold ResidueInvariance.NeZeroAlgebraicNumbersCurData.divisorsImageInr
    rw [hLogBoundAlgebraicNumbers_3, hn', ← hay]
    rfl
  · unfold ResidueInvariance.NeZeroAlgebraicNumbersCurData.gMemIdeal ResidueInvariance.NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage
    rw [hLogBoundAlgebraicNumbers_3, hn']
    rfl
  · intro u hu
    have hU := shiftGt E hJImpl hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.submoduleInProof_5 1 (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o), hUx.1.comp (lieLeNorm (E.w.linearIndependentMemSubmodule 1)), ?_, ?_⟩
    · rw [hLogBoundAlgebraicNumbers_3]
      exact addBound_407 E hJImpl hxy u hu hd hPowEqBy_538
    · have h1 := depthGtSubmodule_2 E a q _ hCardEqBy_80 elimSym_2 hU
      have h2 := depthGtMatrix E hm1 hmn hxy a (fun z => (elimSym_2 z).2.2.2.1) h1
      have hV : (fun α : Option (TopGoodCutEqnData x y ⊕ Unit) =>
          α.elim (E.w.submoduleInProof_5 1 (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)) fun γ => E.w.submoduleInProof_5 1 (divisorsImage.U γ)) =
          fun β => E.w.submoduleInProof_5 1 (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o)
            (matrixInProof_57 x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [matrixInProof_57]
        · simp [matrixInProof_57, divisorsImage, expIdentity_140, submoduleExpIdentity_18, Function.update_of_ne γ.2.1]
        · cases u'; simp [matrixInProof_57, divisorsImage, expIdentity_140, submoduleExpIdentity_18, Function.update_of_ne hxy.symm]
      rw [hLogBoundAlgebraicNumbers_3]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold ResidueInvariance.NeZeroAlgebraicNumbersCurData.FinrankNatDegreeCondition
    rw [hLogBoundAlgebraicNumbers_3]
    have hScEqHn : ∀ z, E.MatrixPosCardBitsData m (artinLSeriesLocalResolutionData_5 a x y z) (q z) := by
      intro z
      unfold artinLSeriesLocalResolutionData_5
      split_ifs with hzx hzy
      · rw [hzx]; exact depthInProof_26
      · rw [hzy]; exact hfxy
      · exact elimSym_2 z
    have hXLeExp : ∀ z, IsUniformLocal (X z) := fun z => ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory.artinLSeriesLocalResolutionData_4 E.w X hJImpl z
    have h1 := depthGtSubmodule_2 E (artinLSeriesLocalResolutionData_5 a x y) q X hCardEqBy_80 hScEqHn hXLeExp
    have h2 := depthGtMatrix E hm1 hmn hxy (artinLSeriesLocalResolutionData_5 a x y) (fun z => (hScEqHn z).2.2.2.1) h1
    have ha : divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, divisorsImage.τ) (some (.inr ()), divisorsImage.τ) =
        fun i => artinLSeriesLocalResolutionData_5 a x y (matrixInProof_57 x y hxy i.1) i.2 := by
      funext p
      exact matrixIdentity_665 a hxy τ heq p
    have hV : divisorsImage.V = fun β => E.w.submoduleInProof_5 1 (X (matrixInProof_57 x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end ArtinLSeries.LocalResolutionData

end
