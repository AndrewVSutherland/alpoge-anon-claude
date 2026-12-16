module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant5
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityLeSubalgebra2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.MatrixLeSubmoduleSubfield

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SuppRpowNonnegTheory.LeOfMaxLeRightLeOfMaxLeLeftTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mulLePow_120 {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (hd0Impl : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have h10Impl : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have memComplSingletonIff_5 : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have hdle : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, h10Impl]; exact hd.trans (mul_le_mul_of_nonneg_left memComplSingletonIff_5 hI)
    nlinarith
  have h8Impl : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul hdle hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, h8Impl]

theorem matrixInProof_137 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      ∀ p ∈ R.logLeFinrank,
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) ≤
          (R.valuationSubringSubalgebra p.1).b
              ((haveI := subalgebraInProof.neZeroInProof
                boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) ⊞₂
                R.subalgebraInProof_13 X Xb)
              ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) +
            subalgebraInProof.I * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := ArtinLSeries.IsLittleOConstIdAtTopIPosTheory.gamPrimitiveElementConstant_2 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := ArtinLSeries.N'EqMemSuppTheory.expIdentityLeSubalgebra (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ gamPrimitiveElementConstant_8 (le_of_max_le_left hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := hc₂ gamPrimitiveElementConstant_8 (le_of_max_le_right hOneBound_41) gam_2 primitiveElementConstantImpl c B
  refine ⟨max 1 (max x₁ x₂), fun subalgebraInProof R hx v hvImpl X Xb hJU p hp => ?_⟩
  have hx1 : 1 ≤ subalgebraInProof.x := (le_max_left _ _).trans hx
  have hd := hx₁ subalgebraInProof R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X Xb hJU
  have hN := hx₂ subalgebraInProof R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => hvImpl p b)
    X Xb hJU
  have hENNRealGt : ArithmeticProofFramework.totalRank (subalgebraInProof.w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact subalgebraInProof.w.W.mass
  have hvol := ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.integralIdentityIdentity (R.submoduleEqv p.1 p.2 (v p) X Xb) (R.submoduleEqv p.1 p.2 (v p) X Xb)).2.1
  have hdn : dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) L2Point.o ≤ radius (R.submoduleEqv p.1 p.2 (v p) X Xb) := by
    have h0 := (R.valuationSubringSubalgebra p.1).surjectiveIffValuation.distIdentity_5 (R.submoduleEqv p.1 p.2 (v p) X Xb)
    have h2 := L2Filtration.powIdentity_3 hENNRealGt (R.submoduleEqv p.1 p.2 (v p) X Xb)
    have h3 := valueNonneg (R.submoduleEqv p.1 p.2 (v p) X Xb).shiftByNegFirstMoment
    have h4 := valueNonneg (R.submoduleEqv p.1 p.2 (v p) X Xb)
    have h5 : radius (R.submoduleEqv p.1 p.2 (v p) X Xb).shiftByNegFirstMoment ≤ radius (R.submoduleEqv p.1 p.2 (v p) X Xb) := by
      nlinarith [sq_nonneg (R.submoduleEqv p.1 p.2 (v p) X Xb).firstMoment]
    exact h0.le.trans h5
  haveI := subalgebraInProof.neZeroInProof
  have hl := ArtinLSeries.AbsNonposIffToExtTheory.subLeDist_3 (R.valuationSubringSubalgebra p.1) (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb)
    ((boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) ⊞₂ R.subalgebraInProof_13 X Xb)
    hvol
  have prodMulDistribHprod : dist (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb)
      ((boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) ⊞₂
        R.subalgebraInProof_13 X Xb) ≤
      dist (R.submoduleZMod_17 X) (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) := by
    simpa using distBound (R.submoduleZMod_17 X) (R.subalgebraInProof_13 X Xb)
      (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) (R.subalgebraInProof_13 X Xb)
  have hI : (0 : ℝ) ≤ subalgebraInProof.I := Nat.cast_nonneg _
  have key := mulLePow_120 hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right prodMulDistribHprod (dist_nonneg (x := (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb))
    (y := L2Point.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end ArtinLSeries.SuppRpowNonnegTheory.LeOfMaxLeRightLeOfMaxLeLeftTheory

end
