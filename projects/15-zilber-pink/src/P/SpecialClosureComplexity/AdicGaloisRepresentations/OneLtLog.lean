import P.SpecialClosureComplexity.AdicGaloisRepresentations.CenterInvariant
import P.SpecialClosureComplexity.HilbertFunctionBounds.StarRingAutStar

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.GaloisRepresentations.B1Impl
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.SpecialClosureComplexity.R PureShimura.AdicIndexBounds Polynomial
open Algebra (adjoin)
open SpecialClosureComplexity (adjoinFiniteDimensional aevalIdentity_2)
open InvariantKernel (matrixInProof_8)

theorem totalDegreeEqAeval_2 {n : ℕ} {M e : FlipCondition n ℂ} (d : matrixInProof_16 M) (i : e * e = e) (c : Commute M e) : (minpoly ℂ (M * e)).Separable := by
  have d' : matrixInProof_16 (M * e) := fun W h => d W fun μ v k => sub_add_cancel v (e *ᵥ v) ▸ add_mem
    (h 0 _ (by rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, zero_smul]))
    (h μ _ (by rw [← mulVec_mulVec, mulVec_mulVec v, i, comapValuation c, k, mulVec_smul]))
  refine ((separable_prod_X_sub_C_iff' (f := id) (s := (M * e).finite_spectrum.toFinset)).2 fun _ _ _ _ h => h).of_dvd
    (minpoly.dvd ℂ _ (d'.ext fun μ v k => ?_))
  rw [polynomialIdentity_3 _ _ μ v k, zero_mulVec, smul_eq_zero, or_iff_not_imp_right]
  exact fun z => (eval_prod _ _ _).trans (Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (specIffRange.2 ⟨v, z, k⟩)) (by simp))

theorem oneLtLog (dimInProof_2 : F.LieValuationPrimesCondition) : GaloisRepresentations.MvPolynomialSubgroupCondition := by
  intro D U y e 𝔱 B a f d tiImpl fa ⟨ker, ⟨f1, _, _, f2, _⟩, d0, _, d1⟩ le
  have σ := integralBoundAevalIdentity dimInProof_2 tiImpl
  replace fa := integralBoundIff_2.1 fa
  have N := integralBoundMembership (L := D.L) (V := 𝔱) fun t m => aevalIdentityMembership_12 (W := U) fun b k => by
    obtain ⟨u, p, c, q, rfl⟩ := Submodule.mem_sup.1 (le m)
    rw [addIdentity_2, add_mulVec, mulVecDotProductEq c, cenIff.1 q b k, neg_zero, add_zero]
    exact (aevalIdentity_71 tiImpl.1).2.1 u p b (uLeAevalIdentity k)
  have tMembership := qParamIff ((ker _).1.2 (valueEqZero_5 _))
  have traceEqMul_2 : ∀ x, x ∈ integralBound 𝔱 ↔ ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt a)) *ᵥ x = 0 := fun x => ⟨integralBoundBound (V := ⊥) (fun b m => (algebraMapMapMulVecEq _ b).symm.trans
    ((congrArg _ ((ker b).1.1 m)).trans (map_zero _))) x, fun k => toCMemIntegralBound.2 fun φ => (ker _).1.2 (existsMatrixTrace φ k)⟩
  have evalFderiv : ∀ t ∈ integralBound 𝔱, ad D.L ℂ t ∈ adjoin ℂ {ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt a))} := (integralBoundLeLinearMap (S := (adjoin ℂ
    {ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt a))}).toSubmodule.comap (matrixInProof_14 D.L ℂ))).2 fun t m => by
      change ad D.L ℂ _ ∈ adjoin ℂ _
      rw [algebraMapIdentity_14, algebraMapIdentity_14]
      exact Algebra.adjoin_le (S := ((adjoin ℂ {(ad D.L ℚ (zeroLocusGt a)).map (algebraMap ℚ ℂ)}).restrictScalars ℚ).comap
        (Algebra.ofId ℚ ℂ).mapMatrix) (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton ℂ _)) ((ker t).2 m)
  have f3Impl : aeval (ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt a))) (f.map (algebraMap ℤ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, show ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt a)) = (Algebra.ofId ℤ ℂ).mapMatrix (ad D.L ℤ a) by
      ext i j; simp [ad, linearMapCompLeft, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]; simp only [zsmul_eq_mul], aeval_algHom_apply, f2, map_zero]
  have mulBoundInProof := fun τ : ℂ ≃+* ℂ => mapRatCastApplySymmApplyEq τ (zeroLocusGt a)
  generalize linearMapCompLeft _ (zeroLocusGt a) = A at tMembership traceEqMul_2 evalFderiv f3Impl mulBoundInProof
  have dg := matrixInProof_204 (Separable.of_dvd (by
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 d1
    refine ⟨C (d : ℂ)⁻¹ * u.map (algebraMap ℤ ℂ), C (d : ℂ)⁻¹ * v.map (algebraMap ℤ ℂ), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, k,
      Polynomial.map_natCast, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), map_one]) (minpoly.dvd ℂ _ f3Impl))
  have differentiableOnIdentity : ∀ s ∈ integralBound 𝔱, ∀ t ∈ integralBound 𝔱, ad D.L ℂ s *ᵥ t = 0 := fun s p t q => valueEqZero_130 D.mem (evalFderiv s p) ((traceEqMul_2 t).1 q)
  obtain ⟨R⟩ := valuationSubringInjective _ D.L ℂ _ ⟨_, D.mem⟩ differentiableOnIdentity fun x m => (traceEqMul_2 x).2 (by
    obtain ⟨M, -, k⟩ := dg.fderivIdentity 0
    simp only [zero_smul, sub_zero] at k
    rw [← k x, mulVecDotProductEq A x, mulVec_neg, (traceEqMul_2 _).1 (normalizerIffMul.1 m A tMembership), neg_zero, mulVec_zero])
  have c : ∀ t ∈ integralBound 𝔱, ad D.L ℂ t * e = e * ad D.L ℂ t := fun t m => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (fa.specIdentity_2 σ (N t m) x).symm
  have eT : ∀ b, b ∈ etaleLam e 𝔱 ↔ e *ᵥ b = b ∧ b ∈ integralBound 𝔱 := fun b =>
    ⟨by rintro ⟨t, m, rfl⟩; exact ⟨fa.eeImpl t, tMembership_5 R c m⟩, fun k => ⟨b, k.2, k.1⟩⟩
  have z : ∀ x ∈ etaleLam e 𝔱, (∀ i, e *ᵥ R.z i = R.z i → R.α i x = 0) → x = 0 := fun x m h => by
    obtain ⟨p, q⟩ := (eT x).1 m
    have : ad D.L ℂ x * e = 0 := aEqB_20 R (fun t o => by rw [← mulVec_mulVec, differentiableOnIdentity x q _ (tMembership_5 R c o), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain k | k := mulVecSmulMulVecMulVecEq R fa.id c i
      · rw [k, ((R.mulEqDiagonal_2 x q).2 i).1, h i k, zero_smul]
      · rw [k, mulVec_zero]
    exact fa.xEqZero_6 σ p fun b k => valueEqZero_82 (by rw [← k, mulVec_mulVec, this, zero_mulVec])
  refine ⟨⟨R⟩, ⟨fun b => (eT b).trans (and_congr_right fun k => ⟨fun m s p => differentiableOnIdentity s ((eT s).1 p).2 b m, fun h => (traceEqMul_2 b).2
    ((fa.arithmeticActionImpl σ (N A tMembership) k).trans (h _ ⟨A, tMembership, rfl⟩))⟩), fun s m => totalDegreeEqAeval_2 (dg.subringLinearMap (evalFderiv s ((eT s).1 m).2)) fa.id (c s ((eT s).1 m).2)⟩,
    fun b m => ((eT b).1 m).2, le_antisymm (fun b m => ⟨b, integralBoundIdentity.ge ⟨((eT b).1 m).2, ((eT b).1 m).1 ▸ fa.le b⟩, ((eT b).1 m).1⟩)
      (Submodule.map_mono (integralBoundIdentity.trans_le inf_le_left)), ?_⟩
  intro F
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x m =>
    IsIntegral.tower_top (R := ℤ) ⟨f, f1, aeval_eq_zero_of_mem_rootSet m⟩
  have w : ∀ τ : ℂ ≃+* ℂ, ValuationAlgebraMapCondition F τ (.refl ℂ) → ∀ i, ∃ t : ℂ, τ ∘ R.z i = t • R.z i := fun τ h i => yIdentity_29 R i fun s m => by
    have k := ((R.mulEqDiagonal_2 A tMembership).2 i).1
    obtain ⟨ψ, p⟩ := existsCast (evalFderiv s m)
    rw [p (R.α i A) _ (by
      rw [← mulBoundInProof τ, ← mulVecDotProductEq_9, k, powIdentity_23, mulBoundInProof, h _ (IntermediateField.subset_adjoin ℚ _ (f1.mem_rootSet.2 (by
        have := polynomialIdentity_3 _ (f.map (algebraMap ℤ ℂ)) _ _ k
        rw [f3Impl, zero_mulVec, eq_comm, smul_eq_zero] at this
        exact (eval_map_algebraMap f _).symm.trans (this.resolve_right (valueNeZero_133 R i)))))]; rfl),
      smul_left_injective ℂ (valueNeZero_133 R i) ((p _ _ k).symm.trans ((R.mulEqDiagonal_2 s m).2 i).1)]
  have g : ∀ τ : ℂ ≃+* ℂ, ValuationAlgebraMapCondition F τ (.refl ℂ) → e = e.map τ := fun τ h => by_contra fun q => by
    have k : ∀ i, e *ᵥ R.z i = 0 := fun i => (mulVecSmulMulVecMulVecEq R fa.id c i).resolve_left fun k => coeffReverseNe τ (valueNeZero_133 R i) (by
      obtain ⟨t, p⟩ := w τ h i
      rw [← zero_mulVec (τ ∘ R.z i), ← fa.supportIdentity σ (fa.map τ fun _ _ => integralBoundMembership_2 _) q, ← mulVec_mulVec, ← colIdentity_2, k, p, mulVec_smul, k])
    obtain ⟨x, x1, x2Impl⟩ := fa.ex
    refine x2Impl (z x ((eT x).2 ⟨x1, (iffDec R x).2 fun i => ?_⟩) fun i o => (valueNeZero_133 R i (o.symm.trans (k i))).elim)
    rw [← x1, mulVec_mulVec, aEqB_20 R (M := R.π i * e) (N := 0) (fun t o => by
      rw [← mulVec_mulVec, valueEqZero_248 R i (tMembership_5 R c o), zero_mulVec]) (fun j => by
        rw [← mulVec_mulVec, k, mulVec_zero, zero_mulVec]), zero_mulVec]
  refine ⟨fun i j => TendstoImplicitFunctionOfProdTheory.zMemF fun τ h => (congrFun₂ (g τ h) i j).symm, fun ν ⟨m, q⟩ l => TendstoImplicitFunctionOfProdTheory.zMemF fun τ h => ?_⟩
  obtain ⟨p, o⟩ := (eT ν).1 m
  refine congrFun (sub_eq_zero.1 (z (τ ∘ ν - ν) (sub_mem ((eT _).2 ⟨by rw [g τ h, ← colIdentity_2, p], integralBoundMembership_2 τ o⟩) m) fun i k => ?_)) l
  obtain ⟨r, u⟩ := q _ (specIffRange.2 ⟨_, valueNeZero_133 R i, by rw [← mulVec_mulVec, k, ((R.mulEqDiagonal_2 ν o).2 i).1]⟩)
  obtain ⟨t, s⟩ := w τ h i
  rw [map_sub, sub_eq_zero]
  refine smul_left_injective ℂ (coeffReverseNe τ (valueNeZero_133 R i)) (show _ • _ = _ • _ from ?_)
  rw [u, ← map_ratCast τ, ← u, ← powIdentity_23, ← ((R.mulEqDiagonal_2 ν o).2 i).1, mulVecDotProductEq_9, s, mulVec_smul, ((R.mulEqDiagonal_2 _ (integralBoundMembership_2 τ o)).2 i).1, smul_comm]

end PureShimura.GaloisRepresentations.B1Impl
