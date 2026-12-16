import P.SpecialClosureComplexity.AdicGaloisRepresentations.PowIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d : ℕ} {z : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ}

theorem stabInProof_3 {A : adjoinFiniteDimensional D.n ℚ_[l]} {W : FlipCondition D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ adjoinLeSubmodule A) : W⁻¹ ∈ adjoinLeSubmodule A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (GaloisRepresentations.A.finrankIdentity_12 fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (lamGt u).2, one_mulVec]
theorem polynomialIdentity_2 (oneLtValuation : NumberFieldMvPolynomialCondition_2) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (submoduleInProof_140 : DifferentiableDimCondition) (submodulePderivGt : DiagonalFMembershipSubalgebra) {C : D.BaseBaseIsAlgebraicYData} {k K : snocLast} {y} (R : PrimeMatrixLimTopData C k y) {U t B e ω}
    (G : subgroupInProof_4 D y U t B) (matrixInProof_6 : CoreConditionGeneralPosition D (aevalIdentity_2 D U)) (F : MatrixOverCondition D U e) {p p'} {v : MatrixSubmoduleArithmeticAction p} {v' : MatrixSubmoduleArithmeticAction p'} {σ σ' : matrixInProof_61 k} {E E' x x' w w' divisorsInProof_3 δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀) (h' : SubAevalIdentityCondition C y U t v' E' x' w' divisorsInProof_3 δ') (T : EvalPderivCondition D 𝔱 B₁ z f d)
    (T' : EvalPderivCondition D divisorsInProof_3 B₂ z' f' d') (caImpl : TwoNegPosLieSubalgebraData D.L e (etaleLam e 𝔱)) (ca' : TwoNegPosLieSubalgebraData D.L e (etaleLam e divisorsInProof_3)) (eeImpl : etaleLam e divisorsInProof_3 = etaleLam e (divisorsInProof_3 ⊓ aevalIdentity_2 D U)) {hEval_6 c₂ : ℕ}
    (totalDegreeIffEval : D.MatrixSubmoduleCondition (aevalIdentity_2 D U) hEval_6) (ne : l ≠ p) (ne' : l ≠ p') (hDvd_3 : ¬ l ∣ hEval_6) (nd : ¬ l ∣ d) (natDegreeBound : l ^ (c₂ + 3) ∣ N) (cn : R.addSubgroupLam N σ' σ)
    (fixedFieldMemIcc : ∀ W, expAevalIdentity p w W → subalgebraInProof_9 c₂ (flipCondition l (aevalIdentity_2 D U)) ((flipCondition l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : subringInProof p (3 * N)) (natAbsInProof_2 : subringInProof p' (3 * N))
    {ν : valuationSubringInProof l} {τ : valuationSubringArithmeticAction} (supportEqUpdate : ν.commuteInProof τ) (arithmeticSchemeSetting : τ ∈ matrixInProof_61 K) (m₀ : MulVecLinMatrixCondition D.L e (etaleLam e 𝔱) (etaleLam e 𝔱) τ ω 1) :
    IsUnitSubmonoidCondition D.L e (matrixInProof_8 (isAlgebraicIff (w (3 * N)).1)) ∧ IsUnitSubmonoidCondition D.L e (matrixInProof_8 (isAlgebraicIff (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ matrixInProof_61 K, ∃ g ∈ submonoidInProof_4 D.L e,
      MulVecLinMatrixCondition D.L e (etaleLam e 𝔱) (etaleLam e divisorsInProof_3) τ ω ((matrixInProof_8 (isAlgebraicIff (w' (3 * N)).1))⁻¹ * g * matrixInProof_8 (isAlgebraicIff (w (3 * N)).1)) := by
  obtain ⟨s1, -, s3Impl⟩ := st D U y G.evalInProof_2.1.1
  obtain ⟨-, -, cm, -⟩ := s3Impl e F
  have hOutIdentity : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans natDegreeBound).mul_left _
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, -, hValuationEqMax⟩ := detLog prodEqZero st genIdentity R G matrixInProof_6 F s h ne ν.κ
  obtain ⟨W', -, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum⟩ := detLog prodEqZero st genIdentity R G matrixInProof_6 F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := inlGtInr s1.1.2.1 totalDegreeIffEval hDvd_3
  have subtypeRange := lamGt w2Impl.1.1.1
  have cW : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, subtypeRange, one_mulVec, and_self]
  have hMulLeMulOfNonnegRightIdentity_12 := stabInProof_3 w2Impl.1.1.1 submoduleExpSym
  have subInProof_6 := w2Impl.fderivIdentity.mul v2
  obtain ⟨g, g1, g2⟩ := submodulePderivGt _ D.L _ ⟨_, D.mem⟩ _ π _ ((flipCondition _ (divisorsInProof_3 ⊓ aevalIdentity_2 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (submoduleInProof_36 T nd) hπ
    (addGtSubMem ((powIdentity_19 st G h).2 _ ((T.ker _).1.2 (valueEqZero_5 _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := fixedFieldMemIcc W w1Impl _ (submoduleExpSym a m)
      refine ⟨b, ⟨(cW b).2 ▸ hMulLeMulOfNonnegRightIdentity_12 _ i, (leAntisymmKerEq T).ge j⟩, ((cW (a - b)).2 ▸ normBoundInProof_3 (normBoundInProof_8 w2Impl.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (normBoundInProof_3 (normBoundInProof_8 w2Impl.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (cW _).1])
    ((normIff (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (finrankEqProd (normBoundInProof_8 w2Impl.1).1 _).trans ((nlImpl (normBoundInProof_8 w2Impl.1).2 _).trans (((normIff (norm_nonneg _)).1 (GaloisRepresentations.B.negSubSubAddSubCancel cn _)).trans (normBoundInProof_9 natDegreeBound)))))
    (Submodule.map_le_iff_le_comap.2 (powBoundInProof_125 fun b m => mul_mem hMulLeMulOfNonnegRightIdentity_12 v3 _ (submoduleSubsetSpanMem_2 m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨powBoundInProof_125 (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (cW _).1, gLePow b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (MvPolynomialIsHomogeneousCondition.colIdentity subInProof_6.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine powBoundInProof_125 (S := kroneckerMapEqTrace D.L a) (fun b j => iffAndCongrLeftMulVecMulVec.2 ?_) j
        rw [mulVecDotProductEq, iffAndCongrLeftMulVecMulVec.1 (powBoundInProof_125 (S := kroneckerMapEqTrace D.L (submoduleMatrixProjectiveVarieties b)) (fun a m => iffAndCongrLeftMulVecMulVec.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [addGt_7, canonicalHeightsIdentity, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.finrankIdentity_12 fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 subInProof_6.1.1.1).ne_zero j, finrankIdentity_23, leAntisymmKerEq T]
      refine (Submodule.finrank_mono (s := flipCondition l (aevalIdentity_2 D U) ⊓ flipCondition l 𝔱) (t := flipCondition l (𝔱 ⊓ aevalIdentity_2 D U)) fun a m => iffSubmoduleSubsetSpan.2 fun φ => ⟨iffSubmoduleSubsetSpan.1 m.2 φ, iffSubmoduleSubsetSpan.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (aevalIdentity_2 D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq divisorsInProof_3 (aevalIdentity_2 D U)
      rw [(powIdentity_19 st G h).1, submoduleInProof_140 D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(powIdentity_19 st G h').1] at j
      rw [finrankIdentity_23]; omega)
  have gg : TwoFamGenSymData D.L ν.κ e g := addMemSubgroup g1 (powBoundInProof_125 (S := (subgroupInProof_35 ν.κ e).toSubmodule.comap (matrixInProof_14 D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (submoduleMatrixProjectiveVarieties b))) e
    rw [algebraMapIdentity_2]
    refine cm _ (normalizerIffMul.2 fun _ m' => (Submodule.span_le (p := (integralBound (aevalIdentity_2 D U)).comap (ad D.L ℂ (ν.κ ∘ submoduleMatrixProjectiveVarieties b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ submoduleMatrixProjectiveVarieties b) *ᵥ comapIdentity (isAdicCompleteIdeal a) ∈ integralBound (aevalIdentity_2 D U)
    rw [← matrixInProof_58 (κ := ν.κ), ← piEqSumUnivSumMemEq]
    exact integralBoundMembership_7 (hπ.2.2.2.2 _ (submoduleSubsetSpanMem_2 m) _ (submoduleSubsetSpanMem_2 i)))
  obtain ⟨x1, x2Impl⟩ := hValuationEqMax _ lv
  obtain ⟨y1Impl, y2⟩ := isDedekindDomainHeightOneSpectrum _ natAbsInProof_2
  rw [← GaloisRepresentations.B.canonicalHeightsEqMatrix ν.κ, ← GaloisRepresentations.B.canonicalHeightsEqMatrix ν.κ]
  refine ⟨x1.decreasingByInProof, coeUnitsInvUnits y1Impl.decreasingByInProof, τ, arithmeticSchemeSetting, _, mul_mem (mul_mem
    (y1Impl.withLpEqStar oneLtValuation v2 (norm_sub_rev W' _ ▸ y2 hOutIdentity)) (w2Impl.withLpEqStar oneLtValuation x1 (x2Impl hOutIdentity))) ((x1.mul gg).withLpEqStar oneLtValuation x1 (by
      rw [← mul_sub_one]; exact (nlImpl (instMaxInProof_2 _) _).trans (A.normBoundInProof_23 g1))), ?_⟩
  convert decreasingByMapMul supportEqUpdate caImpl ca' decreasingByEqOne m₀ (subInProof_6.fderivIdentity.mul gg) (eeImpl ▸ etaleLamLeS fun b m => ?_) using 1
  · rw [← evalIff_3 y1Impl.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w2Impl.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (lamGt x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 y1Impl.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, submoduleSubsetSpanMem_2 m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, integralBoundMembership_7 ((leAntisymmKerEq T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (subInProof_6.fderivIdentity.mul gg).decreasingByInProof.2.1, ← mulVec_mulVec, ← mapMulVecEq, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (lamGt subInProof_6.1.1.1).2, one_mulVec, matrixInProof_58]
end PureShimura.GaloisRepresentations.subgroupInProof_6
