module
public import P.SmallPlaneModels.ChartEquations.ExistsAevalPolynomialCoeff
public import P.SmallPlaneModels.BranchClasses.BranchCore
public import P.SmallPlaneModels.AdmissibleFamilies.IntegrableEqExp
public import P.SmallPlaneModels.BranchClasses.AevalAevalEqIsUnit

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {A B : s.σ.Γ}
  {f : BranchCarrier s.σ.g → X.K} {b : CoreBranchComputableGtBranchData s X.F} {P : ModelMvPolynomialDualIsHomogeneous X.F}

theorem NumDenNEqReductionData.eqnLcInvEq (h : C.NumDenNEqReductionData A B P) : P.lcInvCoeff = C.polynomialCoeff A B := by
  rw [ModelMvPolynomialDualIsHomogeneous.lcInvCoeff, h.eqn, h.lcInv]

theorem NumDenNEqReductionData.fieldIdentityChart (h : C.NumDenNEqReductionData A B P) (hb : C.SpecCommRingCatCondition f b)
    (hm : CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) (C.polynomialCoeff A B)) : P.LeadingDenominatorCondition b A B s.reductionInProof := by
  obtain ⟨hgA, absoluteValueInProof_13, hδ⟩ := (C.rangeInProof A).lamNeZero
  obtain ⟨hgB, -, -⟩ := (C.rangeInProof B).lamNeZero
  have hLe_2 : derivationRatFunc X.F X.x (C.toAffinePoint_4 A) ≠ 0 := hδ
  have hPowBound_76 : TranscendentalTranscendentalMonic (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (C.G A) := (C.rangeInProof A).fieldIdentity_2
  obtain ⟨t, -, ht⟩ := hb.chartImpl
  have key : ∀ c' j, aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (b.polynomialMvPolynomial_4 A (s.σ.s c' j)) =
      t • arithmeticInProof_11 e (la c') j * C.existsIsRelPrimePderiv A ^ (4 * s.σ.irredInProof) / derivationRatFunc X.F X.x (C.toAffinePoint_4 A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have hdegImpl : (C.fieldIdentity (.inl A)).transcendentalEqFinrank = s.σ.irredInProof := by
    rw [C.fieldIdentityEqMul]; simp [BasisBranchData.elimInProof_23]
  have hn : 1 ≤ s.σ.irredInProof := by have := s.σ.two_le; simp only [DepTauCardDepData.irredInProof]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?lcInvInProof, ?hCoeffLeMul, ?eqn, ?matrixDet_4, h.normIdentity_2⟩
  case fraction =>
    rw [hb.kerEqIdeal A, ← hPowBound_76.mvPolynomialIffPowerSeries]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, arithmeticInProof_58, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.kerEqIdeal A, ← hPowBound_76.mvPolynomialIffPowerSeries]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ absoluteValueInProof_13), sub_self]
  case wronskian =>
    rw [hb.kerEqIdeal A, ← hPowBound_76.mvPolynomialIffPowerSeries]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.aevalAevalNeZero_5 A B h.num h.den), map_mul, sub_self]
  case lcInvInProof =>
    rw [h.eqn]
    refine ⟨?_, (Frame.rangeMonomialIdentity _).trans_le hdegImpl.le⟩
    have := (Frame.rangeMonomialMonic (η := C.fieldIdentity (.inl A)) (C.arithmeticInProof_65 A B)).coeff_natDegree
    rwa [Frame.rangeMonomialIdentity, hdegImpl] at this
  case hCoeffLeMul =>
    intro j
    have := (C.fieldIdentityInl_3 A B).rangeMonomialLeMul j
    rw [hdegImpl] at this
    rw [h.eqn]
    exact this
  case matrixDet_4 =>
    rw [h.eqnLcInvEq]; exact hm
  case eqn =>
    set n := s.σ.irredInProof with denInProof_13
    set r := C.arithmeticInProof_65 A B with aevalCoeff_6
    set z := aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (b.polynomialMvPolynomial_4 A (s.σ.s A 0)) with algebraMapInProof_189
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.toAffinePoint_4 A) ((C.fieldIdentityInl_2 A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.fieldIdentityInl_3 A B).1.aevalAevalEqZero_2
      rw [as_sum_range_C_mul_X_pow ((C.fieldIdentity (.inl A)).rangeMonomial (C.arithmeticInProof_65 A B)), Frame.rangeMonomialIdentity,
        hdegImpl] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have fMembership : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (s.σ.derivativeInProof_3 b.kerEqIdeal (b.polynomialMvPolynomial_4 A) B) =
        aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (b.polynomialMvPolynomial_4 A (s.σ.s B 0)) ^ (n - 1) * C.existsIsRelPrimePderiv B := by
      rw [DepTauCardDepData.derivativeInProof_3, DepTauCardDepData.aevalAevalIdentity_4 (u := C.toAffinePoint_4 B) (v := C.toAffinePoint_5 B) ?_ ?_
        (DepTauCardDepData.coeffCondition_13 b.core B).derivPowerSeries]
      · have hBe := hb.kerEqIdeal B
        simp only [CoreBranchComputableGtBranchData.kerEqIdeal] at hBe
        rw [hBe, ← denInProof_13]
      · rw [key, key]; simp only [toAffinePoint_4, arithmeticInProof_6, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [toAffinePoint_5, arithmeticInProof_10, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (b.polynomialMvPolynomial_4 A (s.σ.s B 0)) *
        aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (s.σ.derivativeInProof_3 b.kerEqIdeal (b.polynomialMvPolynomial_4 A) B) = r * z ^ n := by
      rw [fMembership, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, aevalCoeff_6, algebraMapInProof_189, arithmeticInProof_65, arithmeticInProof_58, key,
        key, ← denInProof_13]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.kerEqIdeal A, ← hPowBound_76.mvPolynomialIffPowerSeries, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.toAffinePoint_4 A) ((C.fieldIdentityInl_2 A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hzzImpl : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← algebraMapInProof_189, map_mul, hap, hzzImpl, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
