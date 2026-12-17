import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory MvPolynomial

theorem depOut_3 (h : PrimeDepCondition_30) : PrimeDepCondition_25 := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, hRangeEqBy, htrImpl⟩ := fNeSubalgebra (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hAlgebraMapEqAeval_2, hvalImpl⟩ := ht.injectiveIdentity_3
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hzeroImpl : ∀ I l i, dep l ≤ i → p ^ i ≤ mapDomainEqDegree p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [hAlgebraMapEqAeval_2, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hRangeEqBy]
    exact valueEqZero_377 (hN.trans (castPosOutLe ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprodImpl⟩ := hT.appIdentity_2 hc K (Finset.univ.sup dep) fun I l => hzeroImpl I l _ (hM l)
  have realInProof_32 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzeroImpl I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : IsLocalRingIdealCondition p K ν T := hprodImpl ▸ prodMemRange hp realInProof_32 _
  have hε : ∀ I, ((endDep p K N).comp f.toLinearMap) (T.coeff I) = prodGt p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hAlgebraMapEqAeval_2, prodGtEqDep, ← constantCoeffEqCoeff (p := p), ← hRangeEqBy]
    rfl
  refine ⟨_, restrictSupportEqDep hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (depInProof_26 dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero realInProof_32 hM y, ← hprodImpl, ← hvalImpl]
  have hinv : ∀ y y' : Pt p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [htrImpl, htrImpl, ← trdegIdentity_2, hy, depEqAlgHom, AlgHom.id_apply]
  rw [← depIdentity_28 (htrImpl y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, endDepEqDualMap]

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
