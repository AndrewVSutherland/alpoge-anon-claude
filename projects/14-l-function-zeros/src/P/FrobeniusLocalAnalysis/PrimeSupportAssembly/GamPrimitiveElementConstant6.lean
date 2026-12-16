module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityEqDist
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLeSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IPosFlatTheory.SInfEmptyIPosTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem gamPrimitiveElementConstant_7 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2, ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      haveI := subalgebraInProof.neZeroInProof
      ∑ k, (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) - subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / 4 ≤
        (R.valuationSubringSubalgebra p.1).b (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨countablePolynomial, hP⟩ := expIdentityEqDist (L := L) β₀ A a K₀ Q cH
  obtain ⟨cBImpl, hB⟩ := ArtinLSeries.ToExtSuffixConsTheory.distLeSum_3 (L := L) 1 2
  refine ⟨max (max cF 0) (max countablePolynomial cBImpl), ?_⟩
  intro gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  obtain ⟨algebraMapIdentity_13, hxF⟩ := hF gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨mvPolynomialGt_4, hxP⟩ := hP gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hOneBound_41) gam_2 primitiveElementConstantImpl c B
  have hCBound_2 : cBImpl ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hOneBound_41
  refine ⟨max (max algebraMapIdentity_13 3) (max mvPolynomialGt_4 3), ?_⟩
  intro subalgebraInProof R hx p hp X Xb hJU
  haveI := subalgebraInProof.neZeroInProof
  have hSubalgebraEqLeTrans_6 : algebraMapIdentity_13 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hDistIdentity_9 : mvPolynomialGt_4 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  obtain ⟨hFlatEqBy, hCoeffInProof_12, -, -, hAdm, -, -, -, -, -, hcard, -⟩ := hxF subalgebraInProof R hSubalgebraEqLeTrans_6
  have hptImpl := hxP subalgebraInProof R hDistIdentity_9 p hp X Xb hJU
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (hFlatEqBy p (R.subalgebraInProof_18 k)).nonneg ⟨k, rfl⟩ τ u
  have hSLeMul : ∀ k τ u, R.S k τ u ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro k τ u
    have h := hCoeffInProof_12 p (R.subalgebraInProof_18 k) τ u
    have h0 : ∑ k' ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k),
          R.S k' ((R.L' p).frameInProof ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) ≤
        ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k' ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k),
          R.S k' ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) :=
      Finset.single_le_sum (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k),
          R.S k' ((R.L' p).frameInProof ^ i * τ) (u + (i : ℝ) * Real.log (R.L' p).P))
        (fun i _ => Finset.sum_nonneg fun k' _ => hS0 _ _ _) (Finset.mem_range.2 (Nat.succ_pos _))
    have h1 : R.S k τ u ≤ ∑ k' ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k),
          R.S k' ((R.L' p).frameInProof ^ 0 * τ) (u + ((0 : ℕ) : ℝ) * Real.log (R.L' p).P) := by
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.single_le_sum (f := fun k' => R.S k' τ u) (fun k' _ => hS0 _ _ _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    linarith
  have hflatImpl : ∀ k τ j, (R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    intro k τ j
    show ⌊sInf ((fun μ => R.S k τ (Real.log (subalgebraInProof.a₀ / μ))) '' (R.L' p).framePre_2 j)⌋₊ ≤ subalgebraInProof.mvPolynomialInProof_5
    have hs : sInf ((fun μ => R.S k τ (Real.log (subalgebraInProof.a₀ / μ))) '' (R.L' p).framePre_2 j) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) := by
      rcases Set.eq_empty_or_nonempty ((fun μ => R.S k τ (Real.log (subalgebraInProof.a₀ / μ))) '' (R.L' p).framePre_2 j)
        with he | ⟨y, hy⟩
      · rw [he, Real.sInf_empty]
        exact Nat.cast_nonneg _
      · have hb : BddBelow ((fun μ => R.S k τ (Real.log (subalgebraInProof.a₀ / μ))) '' (R.L' p).framePre_2 j) :=
          ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact hS0 _ _ _⟩
        refine (csInf_le hb hy).trans ?_
        obtain ⟨μ, -, rfl⟩ := hy
        have h1 := hSLeMul k τ (Real.log (subalgebraInProof.a₀ / μ))
        have h2 : (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := Nat.cast_nonneg _
        linarith
    exact (Nat.floor_mono hs).trans (Nat.floor_natCast _).le
  have hZBound_4 : (100 : ℝ) ≤ R.Z := R.hZBound
  have hZ0 : (0 : ℝ) < R.Z := by linarith
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos hZ0 _) R.hGamLeSubalgebra
  have hq1Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hPowEqOneLePow_58 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have ha0 : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
  have hβ : R.β = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 := by rw [R.β_eq, ha0]
  have hSubalgebraEqMulPos : 0 < subalgebraInProof.a₀ := by rw [ha0]; exact mul_pos hh hx0
  have filterInProof_54 : 0 ≤ R.β := by rw [hβ]; positivity
  have hValuationIdentity_6 : R.β ≤ subalgebraInProof.a₀ := by rw [hβ]; exact div_le_self hSubalgebraEqMulPos.le (one_le_pow₀ hq1Impl)
  have hHIdentity : (R.L' p).g.β = R.β := R.hEqInProof_5 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold LocalResolutionData.A
    rw [hHIdentity]
    show ((R.β * R.Z).toNNReal : ℝ) = R.β * R.Z
    rw [Real.coe_toNNReal _ (mul_nonneg filterInProof_54 hZ0.le)]
  have hcTImpl : 1 ≤ gam_2 := by
    have hT : (100 : ℝ) ≤ R.Z ^ gam_2 := R.hScEqGam ▸ R.sc'.tEqLeSelfPowLe
    have hgen : ∀ n : ℕ, (100 : ℝ) ≤ R.Z ^ n → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        norm_num at hn
      · exact h
    exact hgen gam_2 hT
  have hOrderOfEqCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨1⟩
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ hq1Impl (by omega)
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hsIImpl : Real.sqrt subalgebraInProof.I ≤ subalgebraInProof.I := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ subalgebraInProof.I by linarith), Real.sqrt_nonneg (subalgebraInProof.I : ℝ)]
  have hxa : (subalgebraInProof.I : ℝ) * subalgebraInProof.x ^ 4 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
    have h1 : (subalgebraInProof.I : ℝ) * subalgebraInProof.x ^ 4 ≤ subalgebraInProof.x ^ a * subalgebraInProof.x ^ 4 :=
      mul_le_mul_of_nonneg_right subalgebraInProof.bMembership_3 (by positivity)
    have h2 : subalgebraInProof.x ^ a * subalgebraInProof.x ^ 4 = subalgebraInProof.x ^ (a + 4) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast]
      norm_num
    have h3 : subalgebraInProof.x ^ (a + 4) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.hANonneg])
    linarith
  have hkeyImpl : Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 * (R.q₀ : ℝ) ^ 3 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 * (R.q₀ : ℝ) ^ 3 := by gcongr
      _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        mul_le_mul hxa hq3 (by positivity) (by positivity)
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.hCardLeZ
  have hSubalgebraEqBy_48 : subalgebraInProof.x ^ 120 ≤ R.Z := by
    have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1Impl)) R.hCardLeZ
    have hSubalgebraIdentity_18 : subalgebraInProof.x ^ ((120 : ℕ) : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.hANonneg])
    rw [Real.rpow_natCast] at hSubalgebraIdentity_18
    linarith
  have hmqImpl : subalgebraInProof.mvPolynomialInProof_5 = ⌈subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2⌉₊ := rfl
  have hLogNonneg : 0 < Real.log subalgebraInProof.x := Real.log_pos (by linarith)
  have hLogIdentity_8 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hMeasurableConstIdentity : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    rw [hmqImpl]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have realInProof_34 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ (R.L' p).Z := by
    show (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ R.Z
    rw [hmqImpl]
    have hy0 : 0 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 3 := by
      have : Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 := pow_le_pow_left₀ hLogNonneg.le hLogIdentity_8 2
      nlinarith
    have hSubalgebraEqLeTrans_14 : (2 : ℝ) ≤ subalgebraInProof.x ^ 117 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 117)
    have hSubalgebraEqOneLePow : (1 : ℝ) ≤ subalgebraInProof.x ^ 3 := one_le_pow₀ hx1
    have h120 : subalgebraInProof.x ^ 3 + 1 ≤ subalgebraInProof.x ^ 120 := by
      rw [show subalgebraInProof.x ^ 120 = subalgebraInProof.x ^ 3 * subalgebraInProof.x ^ 117 by ring]
      nlinarith
    linarith
  have elimSym_2 : ∀ k, (R.L' p).MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q := by
    intro k
    refine ⟨hMeasurableConstIdentity, ?_, realInProof_34, ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion (R.L' p) (hflatImpl k), hAdm⟩
    have h := realInProof_34.trans R.hZLeSc
    exact_mod_cast h
  have hU : IsUniformLocal (fun o => ((fun k => X k o), fun b => Xb b o)) := hJU
  have hjuImpl : (R.L' p).LocalResolutionDataCondition (q := fun _ : R.cardCharZero => subalgebraInProof.q) X :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o k => X k o) (E' := fun o b => Xb b o) hU
  have hdist : dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) L2Point.o ≤ ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hA]
    show _ ≤ R.β * R.Z * R.sc'.T
    rw [R.hScEqGam]
    have e1 : subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 =
        R.β * (Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 * (R.q₀ : ℝ) ^ 3) := by
      rw [hβ, div_mul_eq_mul_div, eq_div_iff hPowEqOneLePow_58.ne']
      ring
    calc dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) L2Point.o ≤ subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 := hptImpl.2
      _ = R.β * (Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 * (R.q₀ : ℝ) ^ 3) := e1
      _ ≤ R.β * R.Z := mul_le_mul_of_nonneg_left hkeyImpl filterInProof_54
      _ ≤ R.β * R.Z * R.Z ^ gam_2 := le_mul_of_one_le_right (mul_nonneg filterInProof_54 hZ0.le) (one_le_pow₀ (by linarith))
  have hErrBound : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / 4 := by
    rw [hA]
    show R.β * R.Z * (R.Z ^ 2)⁻¹ ≤ _
    have e2 : R.β * R.Z * (R.Z ^ 2)⁻¹ = R.β / R.Z := by
      field_simp <;> ring
    rw [e2, Real.rpow_neg hx0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hPowEqLeTrans_58 : (4 : ℝ) ≤ subalgebraInProof.x ^ 112 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 112)
    have h8Impl : 4 * subalgebraInProof.x ^ 8 ≤ subalgebraInProof.x ^ 120 := by
      rw [show subalgebraInProof.x ^ 120 = subalgebraInProof.x ^ 8 * subalgebraInProof.x ^ 112 by ring]
      nlinarith [pow_pos hx0 8]
    have h4 : 4 * subalgebraInProof.x ^ 8 ≤ subalgebraInProof.I * R.Z := h8Impl.trans (hSubalgebraEqBy_48.trans (le_mul_of_one_le_left hZ0.le hI1))
    have hSubalgebraEqPowNonneg : subalgebraInProof.x ^ 8 ≠ 0 := (pow_pos hx0 8).ne'
    have hy0 : 0 ≤ (subalgebraInProof.x ^ 8)⁻¹ := inv_nonneg.2 (pow_pos hx0 8).le
    have hyyImpl : subalgebraInProof.a₀ * (subalgebraInProof.x ^ 8 * (subalgebraInProof.x ^ 8)⁻¹) = subalgebraInProof.a₀ := by rw [mul_inv_cancel₀ hSubalgebraEqPowNonneg, mul_one]
    have hint := mul_le_mul_of_nonneg_left h4 (show 0 ≤ subalgebraInProof.a₀ * (subalgebraInProof.x ^ 8)⁻¹ / 4 by positivity)
    have hbz : R.β / R.Z ≤ subalgebraInProof.a₀ / R.Z := div_le_div_of_nonneg_right hValuationIdentity_6 hZ0.le
    refine hbz.trans ?_
    rw [div_le_iff₀ hZ0]
    linarith [hint, hyyImpl]
  have epInProof_3 : (R.L' p).SubringLamCondition cBImpl := (R.hZBound_2 p.1 p.2).mono hCBound_2
  have hcard1 : (Fintype.card R.cardCharZero : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have key := hB (R.L' p) epInProof_3 (ν := R.cardCharZero) subalgebraInProof.mvPolynomialInProof_5 (fun k => (R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k)))
    (fun _ => subalgebraInProof.q) X hcard1 elimSym_2 hjuImpl ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) hptImpl.1 hdist
  have keyImpl : ∑ k, (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.valuationSubringSubalgebra p.1).b (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := key
  linarith

end ArtinLSeries.IPosFlatTheory.SInfEmptyIPosTheory
