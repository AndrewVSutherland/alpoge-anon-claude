import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.MHg

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 euclideanSpace

theorem hRelAddIdentity.rangeEqIdeal (K : SchemeBranchSmoothCurveIntegralData) (mvPolynomialEqEval_2 : MatrixValCondition) (memSupportIffCoeffSum : MvPolynomialCoeffCondition) (pl : FilterInrGtCondition) {Γ : EncArrTopEncData} {s N T p e : Γ.α → ℕ} {F : ∀ a, LieSubmoduleSubmoduleCondition_2 (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : PrimrecPredEncCondition Γ s) (hN : PrimrecPredEncCondition Γ N) (hT : PrimrecPredEncCondition Γ T) (hp : PrimrecPredEncCondition Γ p) (he : PrimrecPredEncCondition Γ e)
    (hF : TotalDegreeMatrixCondition Γ F) (hy : MatrixMvPolynomialCondition Γ y) (hw : MatrixMvPolynomialCondition Γ w) : MatrixPderivGtNotAndCases Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, AlgImpl (e a) (y a) (g i j)) ∧
        ∀ α, (aevalInProof g (F a)).coeff α ∈ {t | AlgImpl (e a) (w a) t} := by
  have t := fractionRingSubring K hN
  refine inlInProof K t t fun Δ σ μ g hg => inlInProof K (pYImpl K μ t :) (pYImpl K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := renameEqCoeff K μ μ'
  have a1 := valuationIdentity_13 K (pYImpl K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (pV K μ' hg :) hg'
  have hZImpl : TotalDegreeCondition Δ fun b => {t | AlgImpl (e (σ b)) (w (σ b)) t} := aevalIdentity_14 K (Z := fun b => {t | AlgImpl (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((mvPolynomialEqEval_2 Ξ _ (pYImpl K (renameEqCoeff K μ μ'' :) (fractionRingSubring K hp) :) _ _ c (oneLtValuation K (renameEqCoeff K μ μ'' :) he :) (pV K (renameEqCoeff K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((memSupportIffCoeffSum.1 Δ _ (pYImpl K μ (submoduleZMod_12 K (fractionRingSubring K (addGt_3 K hs (coeffEqSupport 1))) t) :)).2 _ _ _ hZImpl
    (((pl Δ _ _ (oneLtValuation K μ hs :) (oneLtValuation K μ hN :)).2 _ (pPImpl K μ hF :)).1 g hg).1 (oneLtValuation K μ he :)).1
  have a2 : MatrixPderivGtNotAndCases Δ fun b => ∀ i j, AlgImpl (e (σ b)) (y (σ b)) (g b i j) := by
    refine algebraicIndependentElim K (pYImpl K μ t :) fun Ξ ρ m i hi => algebraicIndependentElim K (pYImpl K (renameEqCoeff K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := renameEqCoeff K (renameEqCoeff K μ m :) m'
    exact ((mvPolynomialEqEval_2 Ψ _ (pYImpl K M' (fractionRingSubring K hT) :) _ _ _ (oneLtValuation K M' he :) (pV K M' hy :) (e2 K (renameEqCoeff K m m' :) hg (sumInProof K m' hi :) hj :)).2.2 :)
  exact (analyticAtGtPolynomial K a1 (morGt_2 K μ' (analyticAtGtPolynomial K a2 a3) :) :)

theorem projectiveVarietiesMap_8 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → InrGtCondition_4 :=
  fun f memSupportIffCoeffSum _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (hRelAddIdentity.rangeEqIdeal f.toSchemeBranchSmoothCurveIntegralData f.searchInProof_3 memSupportIffCoeffSum pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end ProjectiveVarieties.E
