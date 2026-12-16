module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataIndex
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraDistinct
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IdealInclusionLePow
public import P.GaloisReductionEstimates.UniformModularVariables.IcoLeSqrt
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.RangeLeCard
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LogBound2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.MulLeBMembership

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisSqrtTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem subalgebraBound_21 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (p : R.supp) (b : Fin subalgebraInProof.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / (R.L' p).P) →
    haveI := subalgebraInProof.neZeroInProof
    ∀ X : MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q, IsUniformLocal X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).intermediateFieldAlgebraicClosure,
          radius ((R.L' p).ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j ((R.L' p).flat subalgebraInProof.a₀ (R.S k.1) τ j))) subalgebraInProof.q X) *
            radius ((R.L' p).icoInProof (σ ((R.L' p).logInProof_8 (τ, j))) (subalgebraInProof.mvPolynomialInProof_5 / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨matrixInProof_11, hR⟩ := IntegralZeroIoiTheory.idealInclusionLePow (L := L)
  obtain ⟨c₁, h₁⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := subalgebraDistinct_2 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max matrixInProof_11 3) (max c₁ c₂), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun subalgebraInProof R => absurd R.hANonneg ha⟩
  obtain ⟨x₃, hLogBound_132, hx₃⟩ := LogSqrtOneLeSqrtTheory.logBound_376 a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun subalgebraInProof R hx p b σ algebraMapInProof_146 hσ X hX => ?_⟩
  have hx1 : x₁ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hSubalgebraEqLeTrans_7 : (2 : ℝ) ≤ subalgebraInProof.x := le_trans hLogBound_132 hx3
  obtain ⟨hFlatEqBy, hCoeffInProof_12, -, -, hAdm, -, -, -, -, -, wideAlgebra_4, -⟩ := hx₁ subalgebraInProof R hx1
  obtain ⟨hm1, realInProof_34, -, -, hpc⟩ := hx₂ subalgebraInProof R hx2 p
  obtain ⟨hA1, hA2, hA3⟩ := hx₃ subalgebraInProof.x hx3
  haveI := subalgebraInProof.neZeroInProof
  set E := R.L' p with hE
  have epInProof_3 : E.SubringLamCondition matrixInProof_11 := LocalResolutionData.SubringLamCondition.mono (le_trans (by omega) hc) (R.hZBound_2 p.1 p.2)
  have hLocalResolutionDataIdentity : E.SubringLamCondition 3 := LocalResolutionData.SubringLamCondition.mono (le_trans (by omega) hc) (R.hZBound_2 p.1 p.2)
  have hmn : subalgebraInProof.mvPolynomialInProof_5 ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have hAStrictBound : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1),
      ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, R.S k.1 (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤
        (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
          R.S k (E.frameInProof ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b
            (fun k => R.S k (E.frameInProof ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := hCoeffInProof_12 p b τ u
  have hM0Impl : (0 : ℝ) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by positivity
  have hfleImpl : ∀ (k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat subalgebraInProof.a₀ (R.S k.1) τ j ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 := by
    intro k τ j
    have h : (E.flat subalgebraInProof.a₀ (R.S k.1) τ j : ℝ) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 :=
      SInfNonnegSumSubtypeTheory.flatLeM_2 (hFlatEqBy p b) hM0Impl hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat subalgebraInProof.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ subalgebraInProof.mvPolynomialInProof_5)
  have hdisj : ∀ k k' : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, k ≠ k' → ∀ τ j,
      E.flat subalgebraInProof.a₀ (R.S k.1) τ j = 0 ∨ E.flat subalgebraInProof.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' hkkImpl τ j
    by_cases h : E.flat subalgebraInProof.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (SInfNonnegSumSubtypeTheory.flatEqZero (hFlatEqBy p b) hkkImpl τ j h)
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hx1Impl : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos (by linarith [R.hZBound]) _) R.hGamLeSubalgebra
  have ha₀ : 0 < subalgebraInProof.a₀ := by
    show 0 < subalgebraInProof.h * subalgebraInProof.x
    positivity
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hPosOfMulPosRightIdentity : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have hLogLeS : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le hPosOfMulPosRightIdentity]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast ncardInProof_6
    linarith [Real.exp_one_lt_d9]
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hβ : E.g.β = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.hEqInProof_5 p.1 p.2, R.β_eq]
    rfl
  have realInProof_31 : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.hQBound
        have h2 := R.hLtInProof_5
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.hValuePos_2
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hCardBound_15 : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have hExpEqLeCeil_3 : subalgebraInProof.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈subalgebraInProof.x ^ (2 * (a + 30))⌉₊ from R.hSubalgebraIdentity p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * subalgebraInProof.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * subalgebraInProof.x ^ (a + 30)⌉₊ from R.hLogIdentity_2 p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨hQ1Impl, hSqrtBoundHx1⟩ := SqrtDivOneLeSqrtTheory.sqrtBound_21 hx1Impl ha hExpEqLeCeil_3 hm₁ hLogLeS E.cellInProof
  have hnGe : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log subalgebraInProof.x :=
    SqrtDivOneLeSqrtTheory.logBound_14 hx1Impl hPowEqOneLePow_2 R.hSubalgebraBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hAlgebraMapEqBy_3 : (0 : ℝ) < E.Z := by linarith
  have hSubalgebraEqBy_20 : subalgebraInProof.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : subalgebraInProof.x ^ (120 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hPowEqOneLePow_2
    have h3 := R.hCardLeZ
    have h4 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by positivity
    show subalgebraInProof.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have hCardEqBy_3 : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log subalgebraInProof.x := by
    have h := Real.log_le_log hAlgebraMapEqBy_3 R.sBound_2
    rwa [Real.log_rpow hx0] at h
  have hLogIdentity_8 : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1Impl
  have hAdjoinMembership_3 : (Fintype.card E.w.D : ℝ) * Real.log subalgebraInProof.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * subalgebraInProof.x ^ 2 *
        Real.log subalgebraInProof.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 hLogLeS) hD
    have hq1Impl := subalgebraInProof.logBound_14
    have hq0Impl : 0 ≤ Real.log subalgebraInProof.q := le_trans (by positivity) subalgebraInProof.hPowLeLog
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log subalgebraInProof.q ≤ Fintype.card E.w.D * (2 * subalgebraInProof.x ^ 2) :=
          mul_le_mul_of_nonneg_left hq1Impl h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log subalgebraInProof.x) *
            (2 * subalgebraInProof.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans hCardEqBy_3) (by positivity)
      _ = _ := by ring
  have hF1Impl : (1 : ℝ) ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hIntermediateFieldIdentity_3 : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 := by
    have h1 : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / E.P ≤ subalgebraInProof.bMembership p.1 := by
    have h2 : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * 2 ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast Nat.div_mul_le_self subalgebraInProof.mvPolynomialInProof_5 2
    show _ ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / E.P
    rw [div_le_div_iff_of_pos_right hPosOfMulPosRightIdentity, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have hSubalgebraIdentity_11 : 0 ≤ subalgebraInProof.bMembership p.1 := by
    show 0 ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / E.P
    positivity
  have coefficientNormMvPolynomial : E.Z ^ 3 ≤ E.sc.T := hLocalResolutionDataIdentity.2.1
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := lt_of_lt_of_le (by positivity) coefficientNormMvPolynomial
  obtain ⟨Pm, hSubringGtMvPolynomial⟩ : ∃ Pm : ℝ, Pm = ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log subalgebraInProof.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), radius (E.icoInProof (σ (E.logInProof_8 (τ, j))) (subalgebraInProof.mvPolynomialInProof_5 / 2) X) ≤ Pm := fun τ j =>
    hSubringGtMvPolynomial ▸ CoeToNNRealSumMapToListTheory.icoLeSqrt E _ (algebraMapInProof_146 _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (valueNonneg _) (hπ 1 0)
  have hy : ∀ (k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j (E.flat subalgebraInProof.a₀ (R.S k.1) τ j))) subalgebraInProof.q X) ≤
        Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have elimSym_2 : E.MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j (E.flat subalgebraInProof.a₀ (R.S k.1) τ j))) subalgebraInProof.q := by
      refine ⟨hAStrictBound, hmn, realInProof_34, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ' j' => ?_), hAdm⟩
      unfold LocalResolutionData.artinLSeriesLocalResolutionData
      split_ifs
      · exact (hfleImpl k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E epInProof_3 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q τ j _ X elimSym_2 hX
    have hu : (Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat subalgebraInProof.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hCardBound_15.le]
    have hvImpl : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have hv0Impl : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 hLtOfLtOfLeIdentity.le
    have hy0 := valueNonneg (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j (E.flat subalgebraInProof.a₀ (R.S k.1) τ j))) subalgebraInProof.q X)
    calc _ = Real.sqrt (radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j (E.flat subalgebraInProof.a₀ (R.S k.1) τ j))) subalgebraInProof.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, hvImpl]
          linarith [mul_nonneg hu0 hv0Impl]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 hv0Impl)
  have hsum : ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      radius (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (LocalResolutionData.artinLSeriesLocalResolutionData τ j (E.flat subalgebraInProof.a₀ (R.S k.1) τ j))) subalgebraInProof.q X) *
        radius (E.icoInProof (σ (E.logInProof_8 (τ, j))) (subalgebraInProof.mvPolynomialInProof_5 / 2) X) ≤
      (∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
          Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.cardCharZero // R.subalgebraInProof_18 k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.intermediateFieldAlgebraicClosure : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
          (Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (valueNonneg _)
            (add_nonneg (by positivity) (inv_nonneg.2 hLtOfLtOfLeIdentity.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) hPowEqOneLePow_2
    linarith
  have hJ0Impl : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) hCardBound_15.le
  have hcountImpl := HdisjLeFloorTheory.rangeLeCard_4 (G := L ≃ₐ[ℚ] L) E.intermediateFieldAlgebraicClosure (subalgebraInProof.mvPolynomialInProof_5 / 2)
    (fun (k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}) τ j => E.flat subalgebraInProof.a₀ (R.S k.1) τ j) _ hfleImpl hdisj
    (fun k τ j h => SqrtDivOneLeSqrtTheory.addLeLog_16 E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) hJ0Impl
  have hcard : (Fintype.card {k : R.cardCharZero // R.subalgebraInProof_18 k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) wideAlgebra_4
  have hKpImpl : (E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.monotoneLe_2
    have h2 : (E.g.K : ℝ) = E.N₁ * E.intermediateFieldAlgebraicClosure := by exact_mod_cast E.valuationIdentityIdentity_5
    have h3 : (0 : ℝ) ≤ E.intermediateFieldAlgebraicClosure := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have hINNonneg : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have cardInProof_126 : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 hCardBound_15
  have hs0 : 0 ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hPosOfMulPosRightIdentity.le
  have hsF : Real.sqrt ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have hSqrtLeSqrtIdentity_2 := Real.sqrt_le_sqrt hAdjoinMembership_3
  have coefficientNormInProof := SqrtDivOneLeSqrtTheory.powBoundInProof_344 (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      Real.sqrt (E.flat subalgebraInProof.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    hINNonneg cardInProof_126 hcountImpl (by rw [Real.mul_self_sqrt hCardBound_15.le]) hQ1Impl (Nat.cast_nonneg _) (Real.log_nonneg hq3) hnGe
    (Real.sqrt_nonneg _) hsF hIntermediateFieldIdentity_3 hSubringGtMvPolynomial hs0 hs (Real.sqrt_nonneg _) hSqrtLeSqrtIdentity_2 hA1
  have hMulEqBy_60 : E.Z⁻¹ ≤ subalgebraInProof.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) hSubalgebraEqBy_20
  have hT2Impl := SqrtDivOneLeSqrtTheory.mulLeBMembership (iN := (Real.sqrt E.N₁)⁻¹)
    (spanBoundSubmodule := (Fintype.card {k : R.cardCharZero // R.subalgebraInProof_18 k = b} : ℝ)) (intermediateFieldAlgebraicClosure := (E.intermediateFieldAlgebraicClosure : ℝ)) (Pm := Pm)
    hINNonneg hSqrtBoundHx1 (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) hKpImpl hZ1 coefficientNormMvPolynomial hMulEqBy_60 hSubringGtMvPolynomial
      (by linarith) hIntermediateFieldIdentity_3 hs0 hs (Real.sqrt_nonneg _) hSqrtLeSqrtIdentity_2 hA2
  have hEquivIdentity_5 : E.g.β * (E.Z ^ k')⁻¹ ≤ subalgebraInProof.bMembership p.1 * (subalgebraInProof.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
    have filterInProof_54 : 0 ≤ E.g.β := E.g.hValuePos.le
    have hNormEqNormPosIff : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ subalgebraInProof.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : subalgebraInProof.x ^ (80 : ℝ) ≤ subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith)
      exact h1.trans R.hSubalgebraBound_2
    have hSubalgebraEqBy_22 : subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 2 ≤ subalgebraInProof.bMembership p.1 := by
      show _ ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / E.P
      have hm : (1 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast hAStrictBound
      calc subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 2 ≤ subalgebraInProof.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le hPosOfMulPosRightIdentity realInProof_31
        _ ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le hPosOfMulPosRightIdentity.le) hm
    have heq : E.g.β = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz filterInProof_54
      _ = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-80 : ℝ) := mul_le_mul hSubalgebraEqBy_22 h80 (inv_nonneg.2 hNormEqNormPosIff.le) hSubalgebraIdentity_11
      _ ≤ subalgebraInProof.bMembership p.1 * (subalgebraInProof.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left hA3 hSubalgebraIdentity_11
  have hSubalgebraEqMulNonneg_3 : 0 ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) := mul_nonneg hSubalgebraIdentity_11 (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hINNonneg) le_rfl) ?_
  rw [mul_add]
  linarith

end ArtinLSeries.IsGaloisSqrtTheory

end
