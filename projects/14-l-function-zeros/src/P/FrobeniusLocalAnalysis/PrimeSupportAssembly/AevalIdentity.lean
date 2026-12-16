module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FlatBlock
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSum
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataIndex
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.CastGtNeSec
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraDistinct
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisSqrtTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logUnfold (E : LocalResolutionData L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (algebraMapInProof_146 : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (analyticAtInProof_74 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (hdiscInProof_2 : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logToNNReal σ (m / 2)))) :
    E.SubringLocalResolutionDataCondition m s (E.logToNNReal σ (m / 2)) := by
  classical
  have hvImpl : ∀ τ j d, ((E.logToNNReal σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold LocalResolutionData.logToNNReal
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (algebraMapInProof_146 _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, hdiscInProof_2, ?_⟩
  · rw [← NNReal.coe_le_coe, hvImpl, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans analyticAtInProof_74
    · norm_num
  · unfold LocalResolutionData.logToNNReal
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [hvImpl]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((algebraMapInProof_146 (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold LocalResolutionData.coneAckMembershipNe LocalResolutionData.idealInclusion
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.logToNNReal σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, hvImpl, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans analyticAtInProof_74
        calc E.logToNNReal σ (m / 2) τ j k * (E.framePre_2 j).indicator 1 μ
            ≤ 1 * (E.framePre_2 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.logToNNReal σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, hvImpl, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold LocalResolutionData.univRange
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = V),
            (if x.2 < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem mulLeS_2 (E : LocalResolutionData L) {s : ℝ} {v : LocalResolutionData.PrimesResLargeErrData L} (hs : 0 ≤ s)
    (hvImpl : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.coneAckMembershipNe v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.coneAckMembershipNe v τ k μ = v τ j k := by
      unfold LocalResolutionData.coneAckMembershipNe
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ hNeInProof
        have hn : μ ∉ E.framePre_2 j' := fun h' => hNeInProof (LocalResolutionData.AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.iocIdentity_4 E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact hvImpl τ j k
  · push_neg at h
    have he : E.coneAckMembershipNe v τ k μ = 0 := by
      unfold LocalResolutionData.coneAckMembershipNe
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end ArtinLSeries.IsGaloisSqrtTheory

end

namespace ArtinLSeries.MemSuppDivLeSelfTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aevalIdentity_4 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p : R.supp, (∀ k, (R.L' p).MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q) ∧
    ∀ b : Fin subalgebraInProof.I, ∃ v : LocalResolutionData.PrimesResLargeErrData L,
      (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) v ∧
      (R.L' p).NeZeroSubmoduleCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).coneAckMembershipNe v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).coneAckMembershipNe v τ j μ : ℝ) ≤ subalgebraInProof.bMembership p.1) ∧
      ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
        haveI := subalgebraInProof.neZeroInProof
        ((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe v) + (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) -
            subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
            (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
              ((R.valuationSubringSubalgebra p.1).isUnitIffEval ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe v) subalgebraInProof.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨spanBoundSubmodule, hI⟩ := LocalResolutionData.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := IsGaloisSqrtTheory.subalgebraDistinct_2 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := IsGaloisSqrtTheory.subalgebraBound_21 hH k' β₀ A a K₀ Q cH
  refine ⟨max (max spanBoundSubmodule c₁) (max c₂ c₃), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, hx₃⟩ := h₃ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun subalgebraInProof R hx p => ?_⟩
  have hx1 : x₁ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hPowLeX_3 : (1 : ℝ) ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hFlatEqBy, hCoeffInProof_12, -, -, hAdm, -, hPosIdentity, -, -, -, wideAlgebra_4, -⟩ := hx₁ subalgebraInProof R hx1
  obtain ⟨hm1, realInProof_34, hA0Impl, hSubalgebra_17, hpc⟩ := hx₂ subalgebraInProof R hx2 p
  have epInProof_3 : (R.L' p).SubringLamCondition spanBoundSubmodule := LocalResolutionData.SubringLamCondition.mono (le_trans (by omega) hc) (R.hZBound_2 p.1 p.2)
  have hmn : subalgebraInProof.mvPolynomialInProof_5 ≤ (R.L' p).sc.n := by exact_mod_cast realInProof_34.trans (R.L' p).hZLeSc
  have hAStrictBound : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1),
      ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, R.S k.1 ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
          R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b
            (fun k => R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := hCoeffInProof_12 p b τ u
  have hM0Impl : (0 : ℝ) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by positivity
  have hfleImpl : ∀ (k : R.cardCharZero) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 := by
    intro k τ j
    have h : ((R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j : ℝ) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 :=
      SInfNonnegSumSubtypeTheory.flatLeM_2 (hFlatEqBy p (R.subalgebraInProof_18 k)) hM0Impl (hM (R.subalgebraInProof_18 k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j : ℝ) * 2 ≤ subalgebraInProof.mvPolynomialInProof_5)
  have elimSym_2 : ∀ k, (R.L' p).MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q := fun k =>
    ⟨hAStrictBound, hmn, realInProof_34, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion (R.L' p) (fun τ j => (hfleImpl k τ j).trans (Nat.div_le_self _ _)), hAdm⟩
  refine ⟨elimSym_2, fun b => ?_⟩
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos (by linarith [R.hZBound]) _) R.hGamLeSubalgebra
  have ha₀ : 0 ≤ subalgebraInProof.a₀ := by
    show 0 ≤ subalgebraInProof.h * subalgebraInProof.x
    exact mul_nonneg hh.le (by linarith)
  have hValueNonneg_23 : 0 ≤ 2 * subalgebraInProof.a₀ := by linarith
  have hcard : (Fintype.card {k : R.cardCharZero // R.subalgebraInProof_18 k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) wideAlgebra_4
  have hdisj : ∀ k k' : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat subalgebraInProof.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat subalgebraInProof.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' hkkImpl τ j
    by_cases h : (R.L' p).flat subalgebraInProof.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (SInfNonnegSumSubtypeTheory.flatEqZero (hFlatEqBy p b) hkkImpl τ j h)
  have topInProof_65 : ∀ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat subalgebraInProof.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat subalgebraInProof.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).logInProof_8 x = (R.L' p).logInProof_8 y → x = y :=
    fun k x y hx hy ht => LocalResolutionData.xIdentity_76 (hFlatEqBy p b) k hx hy ht
  have hUnivRange : ∀ V, (R.L' p).univRange
      (LocalResolutionData.artinLSeriesLocalResolutionData_3 fun k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b} => (R.L' p).flat subalgebraInProof.a₀ (R.S k.1)) V ≤
        subalgebraInProof.mvPolynomialInProof_5 / 2 := by
    intro V
    have h : ((R.L' p).univRange
        (LocalResolutionData.artinLSeriesLocalResolutionData_3 fun k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b} => (R.L' p).flat subalgebraInProof.a₀ (R.S k.1)) V : ℝ) ≤
          (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := SInfNonnegSumSubtypeTheory.flatLeM (hFlatEqBy p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).univRange
      (LocalResolutionData.artinLSeriesLocalResolutionData_3  fun k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b} => (R.L' p).flat subalgebraInProof.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        subalgebraInProof.mvPolynomialInProof_5)
  obtain ⟨σ, algebraMapInProof_146, hBBound_11, hdiscInProof_2, evalInProof_33, hmainImpl⟩ := hI (R.L' p) epInProof_3 (ι := {k : R.cardCharZero // R.subalgebraInProof_18 k = b})
    (subalgebraInProof.mvPolynomialInProof_5 / 2) subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) (fun k => (R.L' p).flat subalgebraInProof.a₀ (R.S k.1)) (2 * subalgebraInProof.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) realInProof_34 hmn (fun k τ j => hfleImpl k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj topInProof_65 hUnivRange (fun k τ j h => (hpc k.1 τ j h).2) hSubalgebra_17 hValueNonneg_23
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).mBound
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / (R.L' p).P ≤ subalgebraInProof.bMembership p.1 := by
    have h2 : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * 2 ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast Nat.div_mul_le_self subalgebraInProof.mvPolynomialInProof_5 2
    show _ ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have hLogUnfoldIdentity := IsGaloisSqrtTheory.logUnfold (R.L' p) σ hA0Impl algebraMapInProof_146 hBBound_11 hSubalgebra_17 hs hdiscInProof_2
  refine ⟨(R.L' p).logToNNReal σ (subalgebraInProof.mvPolynomialInProof_5 / 2), hLogUnfoldIdentity, evalInProof_33,
    IsGaloisSqrtTheory.mulLeS_2 (R.L' p) (le_trans (le_trans (algebraMapInProof_146 (1, 0) 0) (hBBound_11 _ _)) hs) hLogUnfoldIdentity.2.2.1,
    fun X Xb hJU => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := by
    have h1 : IsUniformLocal fun o k => X k o := (indepIff.1 hJU).1
    exact ((iffCardSubmoduleIndep (E := X)).1 h1).1
  obtain ⟨xNeZeroIsHomogeneousXNotMem, hClosedBallMembership, -⟩ := isRatLeSqrt (expIdentity subalgebraInProof.w.D subalgebraInProof.q) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
  have hByIdentity_157 : (R.L' p).MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe ((R.L' p).logToNNReal σ (subalgebraInProof.mvPolynomialInProof_5 / 2))) subalgebraInProof.q :=
    ⟨hAStrictBound, hmn, realInProof_34, hdiscInProof_2, hAdm⟩
  have hSubalgebraEqBy_33 : (R.L' p).TopCondition subalgebraInProof.mvPolynomialInProof_5 (2 * (subalgebraInProof.mvPolynomialInProof_5 / 2)) subalgebraInProof.q := by
    have h := ((hPosIdentity p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).mBound
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le subalgebraInProof.mvPolynomialInProof_5 2
  have hm := hmainImpl subalgebraInProof.q xNeZeroIsHomogeneousXNotMem hAdm hSubalgebraEqBy_33 (hPosIdentity p).2.2.2 hClosedBallMembership
  have hl := hx₃ subalgebraInProof R hx3 p b σ algebraMapInProof_146 hBBound_11 xNeZeroIsHomogeneousXNotMem hClosedBallMembership
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
      (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
        ((R.valuationSubringSubalgebra p.1).isUnitIffEval ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe ((R.L' p).logToNNReal σ (subalgebraInProof.mvPolynomialInProof_5 / 2))) subalgebraInProof.q (X k)))) =
      ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
        (R.L' p).S.b ((R.L' p).ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k.1))) subalgebraInProof.q xNeZeroIsHomogeneousXNotMem)
          ((R.L' p).S.isUnitIffEval ((R.L' p).A • (R.L' p).ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe ((R.L' p).logToNNReal σ (subalgebraInProof.mvPolynomialInProof_5 / 2))) subalgebraInProof.q xNeZeroIsHomogeneousXNotMem)) := by
    rw [SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact castGtNeSec (R.L' p) (elimSym_2 k.1) hByIdentity_157 (R.L' p).A hClosedBallMembership (hBoundedDegreeIdentity k.1)
  have hidx : (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) = (R.L' p).CardZModCondition
      (LocalResolutionData.artinLSeriesLocalResolutionData_3 fun k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b} => (R.L' p).flat subalgebraInProof.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end ArtinLSeries.MemSuppDivLeSelfTheory
