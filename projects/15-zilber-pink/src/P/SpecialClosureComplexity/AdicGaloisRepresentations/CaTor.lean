import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ValuationBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.EvalBallCondition

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof_6.N
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul submatrixIdentity_3 addLeMax_4)
variable {n l p : ℕ} [Fact l.Prime] {L : LieLattice n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : FlipCondition n ℂ} {g g' W : FlipCondition n ℚ_[l]} {U : CoeffConstantZeroCondition n}
  {a b : MatrixMvPolynomialCondition n ℚ_[l]} {𝔰 caInProof caInProof_2 : adjoinFiniteDimensional n ℂ}
variable {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d E : ℕ} {z t : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y x : MatrixMvPolynomialCondition D.n ℝ}
variable {v : MatrixSubmoduleArithmeticAction p} {w : ℕ → memPts D.n} {δ₀ : FlipCondition D.n ℚ} {e : FlipCondition D.n ℂ}
theorem tor (ta : subalgebraExpSym) (D : Dt) : ∃ c, ∀ {C : D.BaseBaseIsAlgebraicYData} {y V t p} {v : MatrixSubmoduleArithmeticAction p} {E x w 𝔱 δ₀}, SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ aevalIdentity_2 D V ⊔ D.cenImpl V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ EvalPderivCondition D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => cenIff.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem detLog (prodEqZero : MatrixPrimeCondition) (st : ValuationConditionLieCondition) (genIdentity : SubfieldSubringCondition) (R : PrimeMatrixLimTopData C k y) {σ : matrixInProof_61 k} (G : subgroupInProof_4 D y V t N) (matrixInProof_6 : CoreConditionGeneralPosition D (aevalIdentity_2 D V)) (F : MatrixOverCondition D V e)
    (s : v.σ = σ) (h : SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, expAevalIdentity p w W ∧ TwoFamGenSymData D.L κ e W ∧
      W ∈ adjoinLeSubmodule (flipCondition l (aevalIdentity_2 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ submoduleMatrixProjectiveVarieties a = W *ᵥ submoduleMatrixProjectiveVarieties a) ∧ ∀ M, subringInProof p M → TwoFamGenSymData D.L κ e (canonicalHeights_3 (isAlgebraicIff (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - canonicalHeights_3 (isAlgebraicIff (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨p3Impl, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, w1Impl, w2Impl, -, -, submoduleExpSym⟩ := prodEqZero D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ p3Impl (s ▸ m) k l ne
  have hm := fun M q => ((canonicalHeights D 3).2 _ (((canonicalHeights D 3).1 _).1 (k.zModIdentity M q).1).1).2.2.1
  have h1 : ∀ M, subringInProof p M → ∀ a ∈ aevalIdentity_2 D V, isAlgebraicIff (w M).1 *ᵥ a ∈ aevalIdentity_2 D V := fun M q => by
    rw [← ((genIdentity D).choose_spec y V t N G matrixInProof_6).2.2.1]
    refine (Submodule.span_le (p := (D.aevalEqPolynomial _).comap (isAlgebraicIff (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, MvPolynomialIsHomogeneousCondition.colIdentity (hm M q) a b⟩
  have h2 : ∀ M, subringInProof p M → TwoFamGenSymData D.L κ e (canonicalHeights_3 (isAlgebraicIff (w M).1)) := fun M q => ⟨adjugateMatrixIffNorm.2 ⟨mapMatrixInProof_3 (Rat.castHom ℚ_[l]) (hm M q), instMaxInProof_2 _, _,
    (map_mul (idealEqFinrank ℚ_[l]) _ _).symm.trans ((congrArg _ (idealIdentityIdentity (w M)).1).trans (map_one _)), instMaxInProof_2 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.canonicalHeightsEqMatrix]; exact ((st D V y G.evalInProof_2.1.1).2.2 e F).2.2.2.2.2 _ (k.zModIdentity M q).1 (h1 M q)⟩
  exact ⟨W, w1Impl, ⟨w2Impl, isFractionRingIsAlgebraicIffMem_3 w1Impl v.hp.1 p3Impl ne _ fun M q => (h2 M q).2⟩, isFractionRingIsAlgebraicIffMem_3 w1Impl v.hp.1 p3Impl ne _ fun M q => canonicalHeightsMembership (h1 M q), submoduleExpSym,
    fun M q => ⟨h2 M q, fun d => ((normIff (norm_nonneg _)).1 (w1Impl M q)).trans (normBoundInProof_9 d)⟩⟩
end PureShimura.GaloisRepresentations.subgroupInProof_6.N
namespace PureShimura.GaloisRepresentations.subgroupInProof_6.N
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d : ℕ} {z : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ}
theorem powIdentity_19 {C : D.BaseBaseIsAlgebraicYData} {y t p} {v : MatrixSubmoduleArithmeticAction p} {E x w δ₀} (st : ValuationConditionLieCondition) (G : subgroupInProof_4 D y V t N) (h : SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ aevalIdentity_2 D V = aevalIdentity_2 D V ⊔ algebraMapIdentity_3 D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ aevalIdentity_2 D V, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.evalInProof_2.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [addIdentity_2, add_mulVec]
  · rw [cenIff.1 (s2.ge m.1) s p, G.fullEqSingle.2.2 c' q c m.2, add_zero]
  · rw [mulVecDotProductEq c', cenIff.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end PureShimura.GaloisRepresentations.subgroupInProof_6.N
namespace PureShimura.GaloisRepresentations.subgroupInProof_6.N
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d : ℕ} {z : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ}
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
end PureShimura.GaloisRepresentations.subgroupInProof_6.N
namespace PureShimura.GaloisRepresentations.subgroupInProof_6.N
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {n l : ℕ} [Fact l.Prime] {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {R : PrimeMatrixLimTopData C k y} {σ : matrixInProof_61 k}
variable (R) in
def EvalBallCondition (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (e : FlipCondition D.n ℂ) (K : snocLast) (𝔰 : adjoinFiniteDimensional D.n ℂ) (N : ℕ) (s : matrixInProof_61 k) (ω : FlipCondition D.n ℂ) : Prop :=
  ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ → subringInProof p M → N ∣ M →
    IsUnitSubmonoidCondition D.L e (matrixInProof_8 (isAlgebraicIff (w M).1))⁻¹ ∧ ∃ τ ∈ matrixInProof_61 K, ∃ g ∈ submonoidInProof_4 D.L e, MulVecLinMatrixCondition D.L e 𝔰 (etaleLam e 𝔱) τ ω ((matrixInProof_8 (isAlgebraicIff (w M).1))⁻¹ * g * 1)
theorem ackMembership (mapDomainEqDegree : RangeFilterFiniteDimensional) (ap : SubmoduleCardCondition_2) (hComputableGt_7 : LieSubCondition_2) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (ta : subalgebraExpSym) (sl : MvPolynomialSubgroupCondition) {U t B₀ e 𝔰 ω} {K K' : snocLast}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, submoduleMatrixProjectiveVarieties x ∈ lieSub l C k y) (G : subgroupInProof_4 D y U t B₀) (matrixInProof_6 : CoreConditionGeneralPosition D (aevalIdentity_2 D U)) (F : MatrixOverCondition D U e) (caImpl : TwoNegPosLieSubalgebraData D.L e 𝔰)
    (m : ω ∈ rangeFilter D.L e 𝔰) (fd : FiniteDimensional ℚ K') (kkImpl : K ≤ K') (eK : ∀ i j, e i j ∈ K') (submoduleMatrix_6 : ∀ ν ∈ sNeMass D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (submoduleSubsetSpan : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (matrixInProof_61 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, EvalBallCondition R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨smImpl, -, -, sc, coeffIffRange, -⟩ := (st D U y G.evalInProof_2.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, caInProof, mulMemToSubmodule, normLeR, supportEqUpdate, m₀, z₀, g₀, i₀, t₀⟩ := (mapDomainEqDegree D.n).choose_spec D.L e 𝔰 (detNeZero D.mem) smImpl caImpl ω m K' r fd submoduleSubsetSpan eK submoduleMatrix_6
  obtain ⟨a, sumLeMul, m₁, z₁⟩ : ∃ a : MatrixMvPolynomialCondition D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ caInProof ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ caInProof := by
    obtain ⟨j, hj⟩ := (evalEqZero_8 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, mapMulKeyHconnEq (κ := ν.κ) _ a₀ ▸ caInProof.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [mapMulKeyHconnEq, matrixMapSmulEq, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ analyticAtInProof))
  choose e' he using fun i j => normLeR _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, rangeIff_2⟩ : ∃ V : adjoinFiniteDimensional D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← mapMulVecEq]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have pV : ∀ b, π *ᵥ b ∈ V := fun b => by rw [rangeIff_2, mapMulVecEq, mulVec_mulVec, smImpl.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [rangeIff_2, Lie.colIdentity, piEqSumUnivSumMemEq, mulVec_mulVec, ← smImpl.2.2.1 _ ((rangeIff_2 a).1 p), ← mulVec_mulVec, (rangeIff_2 b).1 q]
  have A₀ := submonoidClosureInduction_2 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have zMod_34 : a ∈ V := by rw [rangeIff_2, ← e₀]; exact mulVecMulVecIsUnitEq A₀ ((caImpl.1 _).1 p₀).1
  have hRangeIffIdentity : ∀ b ∈ V ⊓ kroneckerMapEqTrace D.L a, ν.κ ∘ b ∈ caInProof := fun b q => z₁ _ ((rangeIff_2 b).1 q.1) ((piEqSumUnivSumMemEq _ _).symm.trans (mvPolynomialInProof.2 q.2))
  obtain ⟨β, b1Impl, hβ⟩ := mulEqSubring (sV a zMod_34) fun x p q => by
    have i := coeUnitsInvUnits A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (lamGt A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, mulVecMulVecIsUnitEq i ((rangeIff_2 x).1 p), piEqSumUnivSumMemEq, mulVecMulVecEq i ((rangeIff_2 a).1 zMod_34) ((rangeIff_2 x).1 p), j]
    have := valueEqZero_233 (caImpl.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a zMod_34 x p), mvPolynomialInProof.2 q, mulVec_zero])
    exact mvPolynomialInProof.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, valuationBound, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, submoduleInProof_23 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.xMemV (B := ℂ) (etaleLamLeS (U := U) (fun b q => ?_) (coeffIffRange.ge ⟨_, (rangeIff_2 a).1 zMod_34⟩))
    rw [← matrixInProof_58 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (sMembership_18 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, hSupportMonomialIdentity_2, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, mapMulVecEq, B.canonicalHeightsEqMatrix, mulVec_mulVec, hz, smul_mulVec, ← mapMulVecEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, matrixIff_2.2 f⟩,
      limsupENNRealIdentity (R := R) (σ := ⟨ρ, matrixIff_2.2 f⟩) mk lm ▸ hSupportMonomialIdentity_2⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, mulMemToSubmodule, fun G₀ ixImpl => ?_⟩
  have := tendstoGtAtTop (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.isNonarchimedeanFactorial R l) ixImpl x₀ valuationBound (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, j1Impl, j2Impl⟩ := ((evalEqZero_8 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M mvPolynomialInProof_9 cn h lv matrixInProof_35 => ?_⟩
  obtain ⟨W, -, w2Impl, -, submoduleInProof_20, hValuationEqMax⟩ := detLog prodEqZero st genIdentity R G matrixInProof_6 F mvPolynomialInProof_9 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans matrixInProof_35) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.evalInProof_2.1.1 F T le
  obtain ⟨a', c, hSupportMonomialIdentity_2, c0, ofRealHomInProof_4⟩ := hs _ (B.isNonarchimedeanFactorial R l σ) fun i i' => ((B.mulIff_12.2 cn l i i').trans (normBoundInProof_9 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := hComputableGt_7 _ D.L l ⟨_, D.mem⟩ V β a zMod_34 _ (pV a') sV b1Impl sumLeMul (fun b q b' q' => mvPolynomialInProof.1 (by
    obtain ⟨u, u1, primrecGtUnpair⟩ := t₀.1.ge (hRangeIffIdentity b q)
    obtain ⟨u', wittVector, u4⟩ := t₀.1.ge (hRangeIffIdentity b' q')
    refine (piEqSumUnivSumMemEq (κ := ν.κ) _ _).trans ?_
    rw [← primrecGtUnpair, ← u4]
    exact (mulVecMulVecEq A₀ ((caImpl.1 _).1 u1).1 ((caImpl.1 _).1 wittVector).1).symm.trans (by rw [((caImpl.1 _).1 wittVector).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at ofRealHomInProof_4
    nlinarith [mul_le_mul_of_nonneg_left (A.normBoundInProof_12 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have inrLeValuation := fun g (g1 : ValuationSubringRelativeInequality D.L V g) => addMemSubgroup (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    algebraMapIdentity_2 ν.κ b ▸ smImpl.2.2.1 _ ((rangeIff_2 b).1 q)
  obtain ⟨x1, x2Impl⟩ := hValuationEqMax M lv
  have subtypeRange := lamGt w2Impl.1.1.1
  rw [← B.canonicalHeightsEqMatrix ν.κ]
  refine ⟨coeUnitsInvUnits x1.decreasingByInProof, τ, matrixIff_2.2 fun b q => let ⟨c, u⟩ := normLeR b (kkImpl q); u ▸ supportEqUpdate c, _, mul_mem (mul_mem (x1.withLpEqStar oneLtValuation w2Impl (norm_sub_rev W _ ▸
    x2Impl ((pow_dvd_pow _ j2Impl).trans matrixInProof_35))) ((inrLeValuation g g1).withLpEqStar oneLtValuation (inrLeValuation 1 A.normIffNoncommRing) (A.normBoundInProof_23 g1))) i₀, ?_⟩
  convert decreasingByMapMul supportEqUpdate caImpl ca' A₀ t₀ (w2Impl.fderivIdentity.mul (inrLeValuation g g1)) (etaleLamLeS fun b q => ?_) using 1
  · rw [← evalIff_3 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (lamGt x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, subtypeRange.1, one_mulVec]⟩
  have u1 : a'' ∈ flipCondition l 𝔱 := (leAntisymmKerEq T).le (iffAndCongrLeftMulVecMulVec.2 (by
    have := valueEqZero_136 hSupportMonomialIdentity_2 (submoduleInProof_20 _ ((T.ker _).1.2 (valueEqZero_5 _)))
    rw [matrixMapSmulEq, smul_mulVec, smul_eq_zero_iff_right c0, ← MvPolynomialIsHomogeneousCondition.colIdentity w2Impl.1.1.2] at this
    rw [mulVecDotProductEq, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 w2Impl.1.1.1).ne_zero this, neg_zero]))
  have primrecGtUnpair : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [mapMulVecEq, mapMulVecEq, mulVec_mulVec, mulVec_mulVec, w2Impl.decreasingByInProof.2.1]
  have wittVector := fun b (q : b ∈ flipCondition l 𝔱) => (ca'.1 _).1 ⟨_, integralBoundMembership_7 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨pV (W *ᵥ submoduleMatrixProjectiveVarieties b), mvPolynomialInProof.1 ((piEqSumUnivSumMemEq (κ := ν.κ) _ _).trans (by
    rw [primrecGtUnpair, primrecGtUnpair]
    exact (mulVecMulVecEq w2Impl.decreasingByInProof (wittVector _ u1).1 (wittVector _ (submoduleSubsetSpanMem_2 q)).1).symm.trans ((congrArg _ ((wittVector _ (submoduleSubsetSpanMem_2 q)).2 _ ⟨_, integralBoundMembership_7 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, hRangeIffIdentity c' i, ?_⟩
  rw [mulVecLin_apply, ← mapMulVecEq, ← mulVec_mulVec, show g *ᵥ c' = _ from j', mapMulVecEq, primrecGtUnpair, mulVec_mulVec, evalIff_3 w2Impl.1.1.1, (lamGt w2Impl.decreasingByInProof.1).2,
    one_mulVec, matrixInProof_58]

theorem uniformBoundsArtinLSeries (mapDomainEqDegree : EqvSymCondition → RangeFilterFiniteDimensional) (ap : SubmoduleCardCondition_2) (hComputableGt_7 : LieSubCondition_2) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (jd : RangeFilterMatrixCondition) (wf : ArithmeticBoundConditionCondition) (prodEqZero : MatrixPrimeCondition) (genIdentity : SubfieldSubringCondition) (st : ValuationConditionLieCondition) (ta : subalgebraExpSym) (sl : MvPolynomialSubgroupCondition)
    (S : EvenAevalIdentityValuationData) : ArtinLSeriesCondition_6 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ ikImpl G e K G₀ F fd ixImpl => ?_⟩
  by_cases h : ∃ p, ∃ v : MatrixSubmoduleArithmeticAction p, ∃ E x w 𝔱 δ₀, SubAevalIdentityCondition (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, caImpl, -, -, iooCarrier, sF⟩ := sl D U y e 𝔱 _ z f d G.evalInProof_2.1.1 F T le
  have smImpl := ((st D U y G.evalInProof_2.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, oneMemPow, evalEqFderiv⟩, -⟩ := (wf D.n).choose_spec D.L e _ (detNeZero D.mem) smImpl caImpl
  haveI := (detIdentity_2 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (matrixInProof_61 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, EvalBallCondition R U t e K (etaleLam e 𝔱) N s ω := by
    clear evalEqFderiv
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r tendstoGtAtTop
      obtain ⟨l, lp, mulMemToSubmodule, a⟩ := ackMembership (R := R) (mapDomainEqDegree ch) ap hComputableGt_7 oneLtValuation prodEqZero genIdentity st ta sl (rk D y k U ikImpl G.evalInProof_2.1) G (ty D U y G.evalInProof_2.1).1 F caImpl (oneMemPow (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (iooCarrier i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) tendstoGtAtTop
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => oneMemPow (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos tendstoGtAtTop lp.pos)
      have LatticeSubmoduleCondition := Nat.mul_pos lp.pos P0
      refine ⟨l * P, LatticeSubmoduleCondition, (lp.coprime_iff_not_dvd.2 mulMemToSubmodule).mul_left cp.coprime_mul_right_right, fun G₀ ixImpl => ?_⟩
      obtain ⟨j, g, lamBinEntropy, hg⟩ := a _ (Subgroup.index_inf_ne_zero ixImpl (B.indexDistinct R LatticeSubmoduleCondition).1)
      obtain ⟨N, i, sumSubDistribSubEqAddNegGt, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero ixImpl (B.indexDistinct R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left sumSubDistribSubEqAddNegGt)
      have p1 := zpow_mem (powGt_20 lamBinEntropy.2 (Nat.pos_of_dvd_of_pos sumSubDistribSubEqAddNegGt (pow_pos P0 i)) (sumSubDistribSubEqAddNegGt.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (powGt_20 lamBinEntropy.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have p3Impl : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (sumSubDistribSubEqAddNegGt.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem lamBinEntropy.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv matrixInProof_35 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans matrixInProof_35)
        rw [p3Impl]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.monotoneLe_2 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.monotoneLe_2 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans matrixInProof_35)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, sumSubDistribSubEqAddNegGt, s, ms, hs⟩ := a G₀ ixImpl
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos sumSubDistribSubEqAddNegGt (pow_pos P0 j), fun p v σ E x w divisorsInProof_3 δ₀ q n c h => fin jd smImpl caImpl evalEqFderiv fun ω m =>
    ⟨decreasingByEqOne, hs ω m p v σ E x w divisorsInProof_3 δ₀ _ q (B.mulIff_12.1 c) h (subringInProof_30 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end PureShimura.GaloisRepresentations.subgroupInProof_6.N
