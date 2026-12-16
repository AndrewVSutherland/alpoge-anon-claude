module
public import P.SmallPlaneModels.ChartEquations.Isomorphic
public import P.SmallPlaneModels.ChartEquations.CNeNatDegree
public import P.SmallPlaneModels.ChartEquations.CoeffMemRange
public import P.SmallPlaneModels.ChartEquations.AlgebraMapEqAevalAeval

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) {J : ℝ}
  (he : X.SubmoduleReductionData J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem pairInProof_6 : C.HeightOneSpectrumMonicPolynomialData (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', MatrixAevalIffCondition, hHeValuationBound, heImpl, hA, hB, sinInProof_4⟩ := C.valuationBound_2 l hl
  have submoduleValuationSubring := C.distIdentity_20 he hl (C.pair l).1 heImpl hA
  have arithmeticConstantTuple := C.distIdentity_20 he hl (C.pair l).2 heImpl hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.irredInProof
  set totalDegreeEqElim := derivationRatFunc X.F X.x (X.place l hl).coord
  have hSingleIdentityDivisibility : ∀ a, algebraMap X.K X.L (e a / totalDegreeEqElim ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ submoduleInProof_214 l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.hSubmoduleIdentity_2 l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (arithmeticInProof_11 e (la c) j / totalDegreeEqElim ^ 4) ∈ R.W ∧
      R.existsPresheafStalk (algebraMap X.K X.L (arithmeticInProof_11 e (la c) j / totalDegreeEqElim ^ 4)) = arithmeticInProof_11 e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (arithmeticInProof_11 e (la c) j / totalDegreeEqElim ^ 4) =
        arithmeticInProof_28 (fun a => algebraMap X.K X.L (e a / totalDegreeEqElim ^ 4)) (la c j) := by
      simp only [arithmeticInProof_11, arithmeticInProof_28, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := NumberFieldFinrankCondition.mapNatCastMulMemMem hSingleIdentityDivisibility (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => arithmeticInProof_28 f (la c j)) (funext fun a => (heImpl a).symm)
  have hA0Impl : arithmeticInProof_11 e' (la A) 0 ≠ 0 := hA.lamNeZero.1
  have hv0Impl : R.valuationValueGroup (algebraMap X.K X.L (arithmeticInProof_11 e (la A) 0 / totalDegreeEqElim ^ 4)) = 1 :=
    NumberFieldFinrankCondition.isLocalRingIff.1 (by rw [(hσ A 0).2]; exact hA0Impl)
  have hSqrtNonneg : totalDegreeEqElim ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at hv0Impl
    exact zero_ne_one hv0Impl
  have infinitePlaceInProof_41 : ∀ j, algebraMap X.K X.L (C.arithmeticInProof_58 A B j) =
      algebraMap X.K X.L (arithmeticInProof_11 e (la B) j / totalDegreeEqElim ^ 4) / algebraMap X.K X.L (arithmeticInProof_11 e (la A) 0 / totalDegreeEqElim ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 hSqrtNonneg)]; rfl
  have logHeightLeNum : ∀ j, algebraMap X.K X.L (C.arithmeticInProof_58 A B j) ∈ R.W ∧
      R.existsPresheafStalk (algebraMap X.K X.L (C.arithmeticInProof_58 A B j)) = arithmeticInProof_11 e' (la B) j / arithmeticInProof_11 e' (la A) 0 :=
    fun j => by
      rw [infinitePlaceInProof_41, ← (hσ B j).2, ← (hσ A 0).2]
      exact NumberFieldFinrankCondition.mapInvInvOneMem (hσ B j).1 hv0Impl
  have hVrEqExp : R.valuationValueGroup (algebraMap X.K X.L (C.arithmeticInProof_58 A B 0)) = 1 :=
    NumberFieldFinrankCondition.isLocalRingIff.1 (by rw [(logHeightLeNum 0).2]; exact div_ne_zero hB.lamNeZero.1 hA0Impl)
  have hValuationPolynomial : R.valuationValueGroup (algebraMap X.K X.L (derivationRatFunc X.F (C.toAffinePoint_4 A) (C.toAffinePoint_4 B))) = 1 := by
    have ht : Transcendental X.F (C.toAffinePoint_4 A) := C.transcendentalFunctionField (.inl A)
    rw [algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L ht]
    refine submoduleValuationSubring.isPrimitive.oneIdentity_96 arithmeticConstantTuple.isPrimitive.mem ?_
    rw [arithmeticConstantTuple.hPlaceIdentity]
    exact hB.mvPolynomialInProof_17
  have mvPolynomialInProof_1021 := C.fieldIdentityInl he hl
  have hRenameIdentity : (C.G A).natDegree = n := mvPolynomialInProof_1021.finsuppEqAdd.natDegree_eq.trans ((C.finrankEqElim (.inl A)).trans (mul_one _))
  have hInjectiveIdentity_33 : Function.Injective (mapRingHom (algebraMap R.valuationSubringInProof_11 X.existsCharZeroIsAlgClosed_2)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨subgroupZMod, encodeInProof_10⟩ := NumberFieldFinrankCondition.aevalEqEval_21 (R := R) submoduleValuationSubring.coeff_mem
  obtain ⟨SubmoduleMapMatrixCondition, branchInProof_26⟩ := NumberFieldFinrankCondition.aevalEqEval_21 (R := R) arithmeticConstantTuple.coeff_mem
  have hSubgroupZModIdentity_7 : subgroupZMod.map (mapRingHom R.integerInProof_4) = MatrixAevalIffCondition := by
    ext j i
    rw [NumberFieldFinrankCondition.mapRingHomEqAlgebraMap encodeInProof_10, submoduleValuationSubring.placeReduction]
  have hMapRingHomIdentity_4 : SubmoduleMapMatrixCondition.map (mapRingHom R.integerInProof_4) = hHeValuationBound := by
    ext j i
    rw [NumberFieldFinrankCondition.mapRingHomEqAlgebraMap branchInProof_26, arithmeticConstantTuple.placeReduction]
  have hSubgroupZModEqMonicOfInjective : subgroupZMod.Monic := monic_of_injective hInjectiveIdentity_33 (encodeInProof_10 ▸ mvPolynomialInProof_1021.finsuppEqAdd.monic.map _)
  have hSubgroupZModIdentity_6 : subgroupZMod.natDegree = n := by
    rw [← natDegree_map_eq_of_injective hInjectiveIdentity_33, encodeInProof_10,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective), hRenameIdentity]
  have hNatDegreeEqNatDegreeMap_2 : MatrixAevalIffCondition.natDegree = n := by rw [← hSubgroupZModIdentity_7, hSubgroupZModEqMonicOfInjective.natDegree_map, hSubgroupZModIdentity_6]
  have hNatDegreeIdentity_43 : hHeValuationBound.natDegree = n := by
    have e1 := hA.natDegreeEqDegree
    have e2 := hB.natDegreeEqDegree
    omega
  have fMembership : ∀ (c : s.σ.Γ) (Gc : R.valuationSubringInProof_11[X][Y]) (EvalEvalCondition : (X.place l hl).intermediateFieldInProof_24[X][Y]),
      Gc.map (mapRingHom (algebraMap R.valuationSubringInProof_11 X.existsCharZeroIsAlgClosed_2)) = (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) →
      C.InlConditionLamCondition hl c e' EvalEvalCondition → algebraMap X.K X.L (C.existsIsRelPrimePderiv c) ∈ R.W ∧
        R.existsPresheafStalk (algebraMap X.K X.L (C.existsIsRelPrimePderiv c)) = aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e' (la c)))
          (arithmeticInProof_10 (arithmeticInProof_11 e' (la c))) (derivative (Gc.map (mapRingHom R.integerInProof_4))) := by
    intro c Gc EvalEvalCondition hCoeffMemSubring rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.valuationSubringInProof_11 X.existsCharZeroIsAlgClosed_2)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) := by
      rw [← derivative_map, hCoeffMemSubring, derivative_map]
    rw [PairHeightOneSpectrumRangeLaData.existsIsRelPrimePderiv, NumberFieldFinrankCondition.algebraMapEqAevalAeval_3 hd, ← rc.hPlaceIdentity, ← rc.hPlaceIdentity_2,
      derivative_map]
    exact NumberFieldFinrankCondition.aevalAevalIdentity_5 rc.isPrimitive.mem rc.hAlgebraMapMemPlace _
  obtain ⟨hCoeffMemComap, hPowEqLtOfLeOfLt⟩ := fMembership A subgroupZMod MatrixAevalIffCondition encodeInProof_10 submoduleValuationSubring
  obtain ⟨hpB, hFMembership_3⟩ := fMembership B SubmoduleMapMatrixCondition hHeValuationBound branchInProof_26 arithmeticConstantTuple
  rw [hSubgroupZModIdentity_7] at hPowEqLtOfLeOfLt
  rw [hMapRingHomIdentity_4] at hFMembership_3
  have hElimInrIdentity : algebraMap X.K X.L (C.arithmeticInProof_65 A B) ∈ R.W := by
    rw [PairHeightOneSpectrumRangeLaData.arithmeticInProof_65, map_mul, map_pow]
    exact mul_mem (pow_mem (logHeightLeNum 0).1 _) hpB
  have valueNeZero_14 : R.existsPresheafStalk (algebraMap X.K X.L (C.arithmeticInProof_65 A B)) =
      natDegreeAevalAeval (arithmeticInProof_11 e' (la B)) hHeValuationBound / arithmeticInProof_11 e' (la A) 0 ^ n := by
    rw [PairHeightOneSpectrumRangeLaData.arithmeticInProof_65, map_mul, map_pow, NumberFieldFinrankCondition.huHcardIdentity_2 (pow_mem (logHeightLeNum 0).1 _) hpB,
      NumberFieldFinrankCondition.powIdentity_31, (logHeightLeNum 0).2, hFMembership_3, natDegreeAevalAeval, hNatDegreeIdentity_43, div_pow]
    ring
  have hbound := C.fieldIdentityInl_3 A B
  obtain ⟨N, hTotalDegreeLeD, hHsize_3⟩ := Frame.RelIndexCondition.degreeEqAevalAeval mvPolynomialInProof_1021.finsuppEqAdd hbound.1
  rw [hRenameIdentity] at hTotalDegreeLeD
  have hAevalAevalEqMul : aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N = C.arithmeticInProof_65 A B * C.existsIsRelPrimePderiv A := hHsize_3
  have hdisc := C.coeffEqResultant A B (N := N) ⟨hTotalDegreeLeD, hAevalAevalEqMul⟩
  have hNW : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (submoduleValuationSubring.existsGen.algebraMapIff_11 hTotalDegreeLeD).1 (by rw [hAevalAevalEqMul, map_mul]; exact mul_mem hElimInrIdentity hCoeffMemComap)
  obtain ⟨N', hN'⟩ := NumberFieldFinrankCondition.aevalEqEval_21 (R := R) hNW
  have hArithmetic : natDegreeAevalAeval (arithmeticInProof_11 e' (la B)) hHeValuationBound / arithmeticInProof_11 e' (la A) 0 ^ n *
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e' (la A))) (arithmeticInProof_10 (arithmeticInProof_11 e' (la A))) (derivative MatrixAevalIffCondition) =
      aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e' (la A))) (arithmeticInProof_10 (arithmeticInProof_11 e' (la A))) (N'.map (mapRingHom R.integerInProof_4)) := by
    have h3 : R.existsPresheafStalk (algebraMap X.K X.L (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N)) =
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e' (la A))) (arithmeticInProof_10 (arithmeticInProof_11 e' (la A))) (N'.map (mapRingHom R.integerInProof_4)) := by
      rw [NumberFieldFinrankCondition.algebraMapEqAevalAeval_3 hN', (NumberFieldFinrankCondition.aevalAevalIdentity_5 submoduleValuationSubring.isPrimitive.mem submoduleValuationSubring.hAlgebraMapMemPlace N').2,
        submoduleValuationSubring.hPlaceIdentity, submoduleValuationSubring.hPlaceIdentity_2]
    rw [← h3, hAevalAevalEqMul, map_mul, NumberFieldFinrankCondition.huHcardIdentity_2 hElimInrIdentity hCoeffMemComap, valueNeZero_14, hPowEqLtOfLeOfLt]
  have hMapRingHomEqBy : (N'.map (mapRingHom R.integerInProof_4)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective hInjectiveIdentity_33, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective)]
    exact natDegree_le_of_degree_le hTotalDegreeLeD.le
  have hIsIntegralIdentity_22 := mvPolynomialInProof_1021.abcAndLogarithmicRadicalBoundIffIs hbound.1 hElimInrIdentity
  have hCoeffIdentity_98 : ∀ i, (((C.fieldIdentityInl_2 A B).coeff 0).map (algebraMap X.F X.existsCharZeroIsAlgClosed_2)).coeff i ∈ R.valuationSubringInProof_11 := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.rangeMonomialCoeff hIsIntegralIdentity_22 0 i)
  obtain ⟨c', hc', hTotalDegreeEqBy_4⟩ := NumberFieldFinrankCondition.algebraMapEqNatDegree (R := R) hCoeffIdentity_98
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * resultantDerivative n subgroupZMod = resultant subgroupZMod N' n n := by
    apply map_injective (algebraMap R.valuationSubringInProof_11 X.existsCharZeroIsAlgClosed_2) Subtype.val_injective
    rw [hres, encodeInProof_10, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← resultantDerivativeIdentity,
      encodeInProof_10]
    rfl
  have hIntegerEqResultant : (-1) ^ n * c'.map R.integerInProof_4 * resultantDerivative n MatrixAevalIffCondition = resultant MatrixAevalIffCondition (N'.map (mapRingHom R.integerInProof_4)) n n := by
    have h := congrArg (Polynomial.map R.integerInProof_4) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← resultantDerivativeIdentity,
      hSubgroupZModIdentity_7, hres] at h
    rwa [hSubgroupZModIdentity_7] at h
  obtain ⟨hc0, hFinrankIntermediateField, hcop⟩ := CoeffConditionNatDegreeMvData.cNeNatDegree_2 hA hB hNatDegreeEqNatDegreeMap_2 sinInProof_4 hMapRingHomEqBy hArithmetic hIntegerEqResultant
  have hlc : ((-1) ^ n * c'.map R.integerInProof_4).coeff (n * n) ≠ 0 := by
    rw [← hFinrankIntermediateField, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have hLeadingCoeffEqAlgebraMap : R.integerInProof_4 (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).intermediateFieldInProof_24[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := NumberFieldFinrankCondition.isUnitInProof_62 hLeadingCoeffEqAlgebraMap
  have hAlgebraMapEqCoeff : algebraMap X.F X.existsCharZeroIsAlgClosed_2 (((C.fieldIdentityInl_2 A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.existsCharZeroIsAlgClosed_2) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have hDetDistinct : (c'.coeff (n * n) : X.existsCharZeroIsAlgClosed_2) ≠ 0 := fun h =>
    hLeadingCoeffEqAlgebraMap (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have hCoeffNeMapZero_2 : ((C.fieldIdentityInl_2 A B).coeff 0).coeff (n * n) ≠ 0 := fun h => hDetDistinct (by rw [← hAlgebraMapEqCoeff, h, map_zero])
  have hCoeffEqBy_24 : ((C.fieldIdentityInl_2 A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.rangeMonomialLeMul 0
    have hη : (C.fieldIdentity (.inl A)).transcendentalEqFinrank = n := (C.finrankEqElim (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, hvImpl⟩ : ∃ v : R.valuationSubringInProof_11, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, hvImpl])
    rw [hTotalDegreeEqBy_4]
    exact natDegree_map_le.trans hCoeffEqBy_24
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans hCoeffEqBy_24⟩, ⟨Polynomial.C v * c', resultantDerivative n subgroupZMod, hm, ?_, ?_, ?_⟩,
    fun j => (logHeightLeNum j).1, hVrEqExp, hValuationPolynomial⟩
  · show (Polynomial.C (((C.fieldIdentityInl_2 A B).coeff 0).coeff (n * n))⁻¹ * (C.fieldIdentityInl_2 A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ hCoeffNeMapZero_2]
  · refine isCoprimeInProof_10 R.integerInProof_4 (fun a ha => NumberFieldFinrankCondition.isUnitInProof_62 ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← resultantDerivativeIdentity, hSubgroupZModIdentity_7]
    have hu' : IsUnit (R.integerInProof_4 v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, hvImpl, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.fieldIdentityInl_2 A B).coeff 0).coeff (n * n))⁻¹ * (C.fieldIdentityInl_2 A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, hAlgebraMapEqCoeff]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val hvImpl
  · rw [← resultantDerivativeIdentity, encodeInProof_10, resultantDerivativeIdentity]

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
