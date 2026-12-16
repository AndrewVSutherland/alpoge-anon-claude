import P.SpecialClosureComplexity.AdicGaloisRepresentations.ExistsSubmodule2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ExistsSubmodule3
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PrimeSubring
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ExistsSubmoduleSubalgebra2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ExistsSubmodule
import P.SpecialClosureComplexity.HilbertFunctionBounds.AddBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.AbsoluteValueEqNorm

set_option autoImplicit false
namespace PureShimuraBounds.ValInvImpTheory
open PureShimura GaloisRepresentations SpecialClosureComplexity
theorem addBoundOneIdentity : CanonicalHeightsSubgroupZMod_4 := fun lv addBound_3 dimInProof_2 _ _ _ _ p r mvPolynomialSubring S x rk ty => by
  have ne := SubgroupEquivSubCondition.addBound_229
  have fullCondition_65 := fullCondition_4; have oneIdentity_20 := B.oneIdentity_20; have submoduleBound_3 := B.submoduleBound_3; have oneLtValuation := fullCondition_3; have mk := matrixLim; have fullCondition_66 := mulIdentityLieIdeal
  have := finInProof_11; have := GaloisRepresentations.A.measureMa; have := GaloisRepresentations.A.submodulePderivGt; have := GaloisRepresentations.A.degreeEqPow; have := GaloisRepresentations.A.finrankStrongInductionOn; have := B1Impl.valuationSubringInjective; have := expAevalIdentity.mvPolynomialXCharpoly; have log := haveICharZeroOfInjectiveAlgebraMap
  have pxImpl := AdicIndexBounds.expAevalIdentity.polynomialIdentityLog; have := leAntisymmFinrankBound
  have : PrimeMatrixCondition_6 := ringHomMapMatrix oneLtValuation
  have commuteRefl : ValuationConditionLieCondition := by apply CardConditionSubmonoidEndCondition <;> with_reducible assumption
  have gen : SubfieldSubringCondition := by apply SubringContainsSpecialLinear_7 <;> with_reducible assumption
  have ta : subalgebraExpSym := by apply MulVecSingleOneCastInjectiveTheory.aevalIdentity_46 <;> with_reducible assumption
  have oneLtLog : GaloisRepresentations.MvPolynomialSubgroupCondition := by apply B1Impl.oneLtLog <;> with_reducible assumption
  have idealMvPolynomial : ValuationPrimesAevalIdentity_2 := by apply B1Impl.sepMatrix <;> with_reducible assumption
  have inrEqPow : ValuationPrimesAevalIdentity := by apply B1Impl.replaceMatrix <;> with_reducible assumption
  have jd : RangeFilterMatrixCondition := by apply subgroupInProof_6.impHa <;> with_reducible assumption
  have rangeLeStar : DetDiagonalFMembershipCondition := by apply MonoCondition.submoduleCastPos <;> with_reducible assumption
  have ch : ∀ {R}, ValInvImpTheory.SubmoduleSubmoduleCondition R → ∃ c ≤ A 9 R, primeSizedMatrix c := fun a => existsSubmodule_6 a.1 a.2.1 p a.2.2 r
  have memSupportIffCoeffSum : ∀ {D U₀ R}, ValInvImpTheory.SubmoduleSubmoduleCondition R → SelMinpolyIdentityPrimeTopData S D U₀ R → ∃ c ≤ A 80 R, primeInProof_6 S D c := fun a i => natDegreeEqQ (E.SquarefreeCondition.existsSubmodulePrime_2 a.1 S _ i.minpolyIdentity.2)
  have zMod_10 : ∀ {D U₀ R}, SelMinpolyIdentityPrimeTopData S D U₀ R → ∃ c ≤ A 9 R, ∃ n ≤ A 9 R, evalGtSubgroupZMod S D c n := fun i => i.hasDerivAtEqEta.imp fun _ h => ⟨powIdentity_2 h.1, analyticAtInProof h.2⟩
  have pl : ∀ {D U₀ D' factInProof_3 R}, ValInvImpTheory.SubmoduleSubmoduleCondition R → SelMinpolyIdentityPrimeTopData S D U₀ R → SelMinpolyIdentityPrimeTopData S D' factInProof_3 R → ∃ c ≤ A 80 R, sizedMatrixEvalGt_2 S D D' c := fun a i i' =>
    filterInProof_4 (B.existsSubmodule_10 (factorialBound a.1) (ch a) fullCondition_65 ne oneLtValuation log fullCondition_66 (powIdentity_2 i.sz.1) (powIdentity_2 i'.sz.1) (zMod_10 i) (zMod_10 i'))
  have notBallCountable : ∀ {D U₀ R}, ValInvImpTheory.SubmoduleSubmoduleCondition R → SelMinpolyIdentityPrimeTopData S D U₀ R → ∃ N ≤ A 80 R, ∃ ζ, IsAlgebraicSubringCondition (A 80 R) ζ ∧ ∃ c ≤ A 80 R, sizedMatrixEvalGt S D U₀ c N ζ := fun a i => by
    have : E.EqvSymCondition → SubmoduleFiniteDimensionalCondition := fun _ => (ch a).imp fun _ h => h.2
    obtain ⟨r₀, b, _, r2, factorialBoundIdentity, ⟨c, c', b', ζ, z, prodEqZero⟩, -⟩ := i.prodEqZero
    exact ⟨r₀, powIdentity_2 b, ζ, coeffGtLePow z (powIdentity_2 le_rfl), filterInProof_4 (B.existsSubmodule_23 (factorialBound (j := 15) a.1) dimInProof_2 expAevalIdentity.addBoundContinuous oneLtValuation log fullCondition_66 submoduleBound_3 commuteRefl idealMvPolynomial
      (by apply B.topFactorialBound <;> with_reducible assumption) x rk i.selImpl r2 factorialBoundIdentity (powIdentity_2 b') prodEqZero (natDegreeEqQ (E.SquarefreeCondition.existsDetNatAbs_2 a.1 S _ i.minpolyIdentity.1))
        (filterInProof_4 (B1Impl.existsSubmodule_28 (factorialBound a.1) fullCondition_66 _ (powIdentity_2 i.sz.1) (detBound_2 a.1 i.sz))))⟩
  refine ⟨fun D U₀ R a i => filterInProof_4 (MvPowerSeriesMonomialCondition.coefficientNormInProof_20 (factorialBound a.1) fullCondition_65 mk pxImpl commuteRefl log addBound_3 ty (memSupportIffCoeffSum a i) (pl a i i) (notBallCountable a i)
    (filterInProof_4 (B1Impl.elimGt_9 (factorialBound a.1) dimInProof_2 D (powIdentity_2 i.sz.1) (detBound_2 a.1 i.sz)))), fun D D' U₀ factInProof_3 f R a i ⟨cr, smImpl, lm, _⟩ i' hf => ?_⟩
  have c : E.EqvSymCondition → SubmoduleFiniteDimensionalCondition := fun _ => (ch a).imp fun _ h => h.2
  have : E.EqvSymCondition → RangeFilterFiniteDimensional := fun h => subgroupInProof.haveIIntermediateField finInProof_11 (c h) fullCondition_65 oneIdentity_20
  have st : subgroupInProof_6.N.ArtinLSeriesCondition_6 S := by apply subgroupInProof_6.N.uniformBoundsArtinLSeries <;> with_reducible assumption
  obtain ⟨r₀, b, _, r2, factorialBoundIdentity, -, prodEqZero⟩ := i.prodEqZero
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', b', prodEqZero⟩ := prodEqZero ⟨by_contra fun e => d.cut.existsMvPolynomialIdeal.1.1 (funext fun i => absurd i.pos e), d.cut.existsMvPolynomialIdeal.1.2⟩
  have boundedDegreeRename_2 : EffectiveWitnesses.ofRealIdentity_4 D.n ≤ A 4 R := evalGtIdentity a.1 (traceEqZero a.1 (finrankEqSubmodule a.1 (ValInvImpTheory.ad a.1 (powIdentity_2 i.sz.1) (coeffEqSupport a.1 (by decide))) (powIdentity_2 i.sz.1))) (traceEqZero a.1 (powIdentity_2 i.sz.1))
  have t := MulVecSingleOneCastInjectiveTheory.existsSubmodule_33 a.1 D i.sz lm
  exact filterInProof_4 (MvPowerSeriesMonomialCondition.existsSubmoduleSubalgebra_3 (factorialBound a.1) fullCondition_65 mk pxImpl (st x.ar.2.1 rk ty) (memSupportIffCoeffSum a i) (memSupportIffCoeffSum a i') (pl a i i') (notBallCountable a i) (notBallCountable a i') (powIdentity_2 b)
    (filterInProof_4 (MvPowerSeriesMonomialCondition.existsSubmodule_24 (factorialBound a.1) inrEqPow fullCondition_5 log fullCondition_65 commuteRefl pxImpl ty (mulEqZero_10 a.1 addBound_3 dimInProof_2 commuteRefl D smImpl) (powIdentity_2 b) r2 factorialBoundIdentity (powIdentity_2 b') prodEqZero))
    (filterInProof_4 (subgroupInProof_6.existsSubmodule_17 (factorialBound (j := 41) a.1) (natDegreeEqQ (ch a)) fullCondition_65 oneIdentity_20 oneLtValuation jd submoduleBound_3 gen commuteRefl leAntisymmFinrankBound oneLtLog GaloisRepresentations.A.submodulePderivGt S ty (powIdentity_2 hf) D (powIdentity_2 i.sz.1)
      (filterInProof_4 (MonoCondition.existsSubmodule_15 (factorialBound (j := 29) a.1) rangeLeStar submoduleBound_3 gen commuteRefl S x.ar.2.2.2.2.2.2.2 ty D (powIdentity_2 i.sz.1) (up (detBound_2 a.1 i.sz)) (natDegreeEqQ t)
        (filterInProof_4 (existsSubmodule_35 (factorialBound (j := 15) a.1) D (powIdentity_2 i.sz.1) (up boundedDegreeRename_2) (filterInProof_4 (mvPolynomialSubring _ _ (factorialBound (j := 6) a.1) (evalGtIdentity a.1 (ValInvImpTheory.ad a.1 boundedDegreeRename_2 (coeffEqSupport a.1 (by decide)))
          (ValInvImpTheory.ad a.1 (ValInvImpTheory.ad a.1 (coeffEqSupport a.1 (by decide)) (powIdentity_2 i.sz.1)) (powIdentity_2 i.sz.1))))))))) (natDegreeEqQ t)))
    (MvPowerSeriesMonomialCondition.primeSubring_2 lv dimInProof_2 B1Impl.impCoprimeFactorialOfLt fullCondition_2 submoduleBound_3 log finInProof_11 ta oneLtLog commuteRefl gen pxImpl x.prodEqZero.2.2.2.2.1 ty D' D _))
end PureShimuraBounds.ValInvImpTheory
