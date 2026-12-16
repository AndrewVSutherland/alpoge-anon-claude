module
public import P.SmallPlaneModels.ChartEquations.Isomorphic
public import P.SmallPlaneModels.ChartEquations.CNeNatDegree
public import P.SmallPlaneModels.ChartEquations.AevalAevalIdentity
public import P.SmallPlaneModels.ChartEquations.IsIntegralAdjoin
public import P.SmallPlaneModels.ChartEquations.ZeroModByMonicMapRingHom

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.DegreeLtDegreeAevalAevalReduction A num (C.arithmeticInProof_58 A B 1 * C.existsIsRelPrimePderiv A))
  (hden : C.DegreeLtDegreeAevalAevalReduction A den (C.arithmeticInProof_58 A B 0 * C.existsIsRelPrimePderiv A))
include hnum hden

omit hnum hden in
private theorem valueNeZero_518 : derivationRatFunc X.F (C.toAffinePoint_4 A) (C.toAffinePoint_4 B) ≠ 0 := by
  have hA' := ((C.rangeInProof A).fieldIdentity_2).transcendental
  have hA := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L hA'
  have hB := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L ((C.rangeInProof B).fieldIdentity_2).transcendental
  intro h0
  have h1 := mulIdentity_36 hA hB (algebraMap X.K X.L (C.toAffinePoint_4 A))
  rw [oneIdentity_3 hA, ← algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem aevalAevalEqPow :
    aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) den num) =
      C.existsIsRelPrimePderiv A * (C.arithmeticInProof_58 A B 0 * C.existsIsRelPrimePderiv A) ^ 2 * derivationRatFunc X.F (C.toAffinePoint_4 A) (C.toAffinePoint_4 B) := by
  have hp := (C.rangeInProof A).fieldIdentity_2
  have hd : derivationRatFunc X.F (C.toAffinePoint_4 A) (C.toAffinePoint_4 A) = 1 :=
    NumberFieldFinrankCondition.oneIdentity_145 X.existsCharZeroIsAlgClosed_2 X.L hp.transcendental
  have hderImpl (u : X.F[X][Y]) : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt_4 (C.G A) u) =
      C.existsIsRelPrimePderiv A * derivationRatFunc X.F (C.toAffinePoint_4 A) (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) u) := by
    simpa [hd] using aevalAevalIdentity_3 (derivationRatFunc X.F (C.toAffinePoint_4 A)) hp.aeval_eq_zero u
  obtain ⟨hA0Impl, hP, -⟩ := (C.rangeInProof A).lamNeZero
  obtain ⟨hB0, -, -⟩ := (C.rangeInProof B).lamNeZero
  have hq : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) num =
      C.toAffinePoint_4 B * aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) den := by
    rw [hnum.eq, hden.eq]
    simp only [arithmeticInProof_58, toAffinePoint_4, arithmeticInProof_6]
    field_simp
  simp only [arithmeticGt, map_sub, map_mul, hderImpl]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem aevalAevalNeZero_5 : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) den num) ≠ 0 := by
  obtain ⟨hA0Impl, hP, -⟩ := (C.rangeInProof A).lamNeZero
  obtain ⟨hB0, -, -⟩ := (C.rangeInProof B).lamNeZero
  rw [C.aevalAevalEqPow A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.valueNeZero_518 A B)
  simp only [arithmeticInProof_58]
  exact div_ne_zero hB0 hA0Impl

omit hnum hden in
private theorem valuationLeOne_5 {P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.existsCharZeroIsAlgClosed_2]
  exact aevalLeOne P ht _

omit hnum hden in
private theorem wEqOne (P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.subtypeIdentity h0, IsScalarTower.algebraMap_apply X.F X.existsCharZeroIsAlgClosed_2 X.L, P.algebraMapEqZero, neg_zero, WithZero.exp_zero]

private theorem fieldIdentityInl_4 (hlc : C.coeffInProof_15 A B ≠ 0) :
    (C.fieldIdentity (.inl A)).RelIndexCondition (aeval (C.toAffinePoint_4 A) ((C.metricStrictBound A * C.polynomialCoeff A B) ^ (s.reductionInProof - 1)) /
      aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) den num)) := by
  have hA : CoeffConditionNatDegreeMvData _ _ _ := C.rangeInProof A
  have hB : CoeffConditionNatDegreeMvData _ _ _ := C.rangeInProof B
  have hCoeffMemComap := (C.rangeInProof A).fieldIdentity_2
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))).natDegree = s.σ.irredInProof := by
    rw [natDegree_map_eq_of_injective hinj, (C.rangeInProof A).natDegreeEqDegree hg]
    rfl
  have hn1 : 1 ≤ s.σ.irredInProof := by simp only [DepTauCardDepData.irredInProof]; omega
  have hJ0Impl := C.aevalAevalNeZero_5 A B hnum hden
  set J := aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) den num) with hJImpl
  have hxA : algebraMap X.K X.L (C.toAffinePoint_4 A) = arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.toAffinePoint_5 A) = arithmeticInProof_10 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.toAffinePoint_4 B) = arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la B) i) :=
    map_div₀ _ _ _
  have hvalImpl (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) q) =
      aevalAeval (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
        (arithmeticInProof_10 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) := by
    rw [NumberFieldFinrankCondition.algebraMapEqAevalAeval, hxA, hyA, NumberFieldFinrankCondition.aevalAevalEqAlgebraMap_2]
  have fMembership (q : X.F[X]) : algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) q) =
      aeval (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine isIntegralAdjoin_27 X.existsCharZeroIsAlgClosed_2 X.L hCoeffMemComap.transcendental fun P hP => ?_
  have hx : P.1 (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i)) ≤ 1 := by
    rw [← hxA, ← valuationSubringInProof.vAddIffValuation]
    exact hP
  have he : s.reductionInProof - 1 ≠ 0 := by
    simp only [BasisBranchData.reductionInProof]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A * C.polynomialCoeff A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [valuationSubringInProof.valuationIdentity]
  have hFractionalIdealDistinct_3 : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 hJ0Impl
  have h0Impl : algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A * C.polynomialCoeff A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, valuationSubringInProof.valuationIdentityIdentity_2 P (pow_ne_zero _ h0Impl) hFractionalIdealDistinct_3, valuationSubringInProof.orderIdentity_3]
  have ha : 0 ≤ P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A * C.polynomialCoeff A B))) := by
    rw [valuationSubringInProof.vAddIffValuation, fMembership]
    exact valuationLeOne_5 hx _
  have hIdealEqBy_2 : P.valuationIdentity (algebraMap X.K X.L J) ≤
      (s.reductionInProof - 1 : ℕ) * P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A * C.polynomialCoeff A B))) := by
    rcases ha.eq_or_lt with ha0 | ha1Impl
    · have hsplit : algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A * C.polynomialCoeff A B)) =
          algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A)) *
            algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.polynomialCoeff A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at h0Impl
      have hr0 := left_ne_zero_of_mul h0Impl
      have hm0 := right_ne_zero_of_mul h0Impl
      have hrle : 0 ≤ P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A))) := by
        rw [valuationSubringInProof.vAddIffValuation, fMembership]
        exact valuationLeOne_5 hx _
      have hmle : 0 ≤ P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.polynomialCoeff A B))) := by
        rw [valuationSubringInProof.vAddIffValuation, fMembership]
        exact valuationLeOne_5 hx _
      have hsum := ha0
      rw [hsplit, P.orderIdentity_2 hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A))) = 1 := by
        rw [P.subtypeIdentity hr0, show P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.polynomialCoeff A B))) = 1 := by
        rw [P.subtypeIdentity hm0, show P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.polynomialCoeff A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : MvPolynomialSubtypeCondition (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
          (arithmeticInProof_10 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) P := by
        refine hA.finsuppEqAdd.leRflOneBound hx ?_
        rw [hnA, resultantDerivativeIdentity, aeval_map_algebraMap, ← fMembership]
        exact hr1
      have hχ : aevalAeval (C.toAffinePoint_4 A) (C.arithmeticInProof_65 A B) (C.fieldIdentityInl_2 A B) = 0 :=
        (C.fieldIdentityInl_3 A B).1.aevalAevalEqZero_2
      have hχ' : aevalAeval (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
          (algebraMap X.K X.L (C.arithmeticInProof_65 A B))
          ((C.fieldIdentityInl_2 A B).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) = 0 := by
        rw [NumberFieldFinrankCondition.aevalAevalEqAlgebraMap_2, ← hxA, ← NumberFieldFinrankCondition.algebraMapEqAevalAeval, hχ, map_zero]
      have hmonImpl := ((C.fieldIdentity (.inl A)).rangeMonomialMonic (C.arithmeticInProof_65 A B)).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))
      have hlm : algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.polynomialCoeff A B)) =
          algebraMap X.F X.L (C.coeffInProof_15 A B) * algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) ((C.fieldIdentityInl_2 A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (Polynomial.C (C.coeffInProof_15 A B) * (C.fieldIdentityInl_2 A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, wEqOne P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
          (((C.fieldIdentityInl_2 A B).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← fMembership]
        exact hm1
      have hunit := oneIdentity_182 hmonImpl hχ' hx hconst
      rw [C.algebraMapIdentity_231 A B] at hunit
      have hgB := (hA.powIff_28 hB hnA hx).1 hunit
      have hW := aevalAevalEqOne hA hB hgA hgB
      have hJvImpl : algebraMap X.K X.L J = aevalAeval (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
          (arithmeticInProof_10 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))) *
          ((algebraMap X.K X.L (arithmeticInProof_11 e (la B) 0) / algebraMap X.K X.L (arithmeticInProof_11 e (la A) 0)) *
            aevalAeval (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
              (arithmeticInProof_10 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))))) ^ 2 *
          derivationRatFunc X.existsCharZeroIsAlgClosed_2 (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la A) i))
            (arithmeticInProof_6 fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la B) i)) := by
        rw [hJImpl, C.aevalAevalEqPow A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L hCoeffMemComap.transcendental, hxA, hxB, derivative_map, ← hvalImpl, arithmeticInProof_58, map_div₀]
      have hAnalyticOrderAtIdentity : P.valuationIdentity (algebraMap X.K X.L J) = 0 := by
        rw [valuationSubringInProof.valuationIdentity, hJvImpl, hW, WithZero.log_one, neg_zero]
      rw [hAnalyticOrderAtIdentity, ← ha0, mul_zero]
    · have hNdImpl : CoeffCondition_5 s.σ.irredInProof den := by
        obtain ⟨N, hN, hT⟩ := C.existsCoeffCondition A B 0
        rwa [DegreeLtDegreeAevalAevalReduction.isomorphicImpl C A hden hN]
      have hNBound_4 : CoeffCondition_5 s.σ.irredInProof num := by
        obtain ⟨N, hN, hT⟩ := C.existsCoeffCondition A B 1
        rwa [DegreeLtDegreeAevalAevalReduction.isomorphicImpl C A hnum hN]
      have hW := CoeffCondition_5.arithmeticGt ((C.rangeInProof A).coeffCondition_5 hg) hNdImpl hNBound_4
      have hJvImpl := hvalImpl (arithmeticGt (C.G A) den num)
      rw [← hJImpl] at hJvImpl
      have hle := valuationIdentityLeFinrank_2 hA.transcendental hA.placeIffMemMem
        (hW.map (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) (hJvImpl ▸ hFractionalIdealDistinct_3) P
      rw [← hJvImpl, ← hA.finsuppEqAdd.natDegree_eq, hnA] at hle
      have hpp : ((s.reductionInProof - 1 : ℕ) : ℤ) = 4 * (s.σ.irredInProof : ℤ) ^ 2 - 1 := by
        simp only [BasisBranchData.reductionInProof]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.irredInProof ^ 2)]
        ring
      rw [hpp]
      have hLeTransIdentity_3 : (1 : ℤ) ≤ s.σ.irredInProof := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.irredInProof from rfl] at hle
      push_cast at hle
      have hOneBound_43 : 1 ≤ P.valuationIdentity (algebraMap X.K X.L (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A * C.polynomialCoeff A B))) := ha1Impl
      have hm := mul_le_mul_of_nonneg_left hOneBound_43 (show (0 : ℤ) ≤ 4 * (s.σ.irredInProof : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem existsAevalPolynomialCoeff (hlc : C.coeffInProof_15 A B ≠ 0) :
    ∃ U, C.DegreeLtDegreeAevalAevalReduction A U (aeval (C.toAffinePoint_4 A) (C.metricStrictBound A ^ s.reductionInProof * C.polynomialCoeff A B ^ s.reductionInProof) /
      aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (arithmeticGt (C.G A) den num)) := by
  have hCoeffMemComap := (C.rangeInProof A).fieldIdentity_2
  have hn := (C.rangeInProof A).natDegreeEqDegree s.σ.two_le
  have hn1 : 1 ≤ s.σ.irredInProof := by have := s.σ.two_le; simp only [DepTauCardDepData.irredInProof]; omega
  obtain ⟨N, -, hN⟩ := Frame.RelIndexCondition.degreeEqAevalAeval (η := C.fieldIdentity (.inl A)) (y := C.toAffinePoint_5 A)
    (G := C.G A) hCoeffMemComap (C.fieldIdentityInl_4 A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := derivativeEqResultantDerivative (G := C.G A) (n := s.σ.irredInProof) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.polynomialCoeff A B)) %ₘ C.G A, ?_⟩
  convert C.aevalAevalInProof_2 A (N * V * Polynomial.C (C.polynomialCoeff A B)) using 1
  have hUV' := congrArg (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A)) hUV
  rw [map_add, map_mul, map_mul, hCoeffMemComap.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N = _ * C.existsIsRelPrimePderiv A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.reductionInProof = q + 1 := ⟨s.reductionInProof - 1, by
    simp only [BasisBranchData.reductionInProof]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.toAffinePoint_4 A) (C.metricStrictBound A) = C.existsIsRelPrimePderiv A * aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
