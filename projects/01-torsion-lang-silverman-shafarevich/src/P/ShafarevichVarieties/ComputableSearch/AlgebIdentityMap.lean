import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.MHg

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
namespace euclideanSpace

variable (K : SchemeBranchSmoothCurveIntegralData) (memSupportIffCoeffSum : MvPolynomialCoeffCondition) (pf : MatrixMvPolynomialCondition_4) (pl : FilterInrGtCondition) {Γ : EncArrTopEncData} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, LieSubmoduleSubmoduleCondition_2 (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → elimInr (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : PrimrecPredEncCondition Γ s) (hN : PrimrecPredEncCondition Γ N) (he : PrimrecPredEncCondition Γ e)
include K hs hN

theorem elimInrGt : PrimrecPrimrecRelCondition Γ fun a => elimInr (s a) (N a) := submoduleZMod_12 K (fractionRingSubring K (addGt_3 K hs (coeffEqSupport 1))) (fractionRingSubring K hN)

include he

theorem ackMembership (hZImpl : TotalDegreeCondition Γ Z) (hz : MatrixMvPolynomialCondition Γ fun a (u : Fin (e a) × elimInr (s a) (N a)) => z a u.1 u.2)
    (hm : MatrixMvPolynomialCondition Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine algebraicIndependentElim K (fractionRingSubring K he) fun Δ σ μ t ht => analyticAtGtPolynomial K (algebraicIndependentElim K (pYImpl K μ (elimInrGt K hs hN) :) fun Θ τ μ' q hq => ?_)
    (algebraicIndependentElim K (pYImpl K μ (submoduleZMod_12 K (fractionRingSubring K hN) (fractionRingSubring K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (idealMvPolynomial K (renameEqCoeff K μ μ' :) hZImpl (e2 K (renameEqCoeff K μ μ' :) hz (sumInProof K μ' ht :) hq :) :)
  · exact (idealMvPolynomial K (renameEqCoeff K μ μ' :) hZImpl (e2 K (renameEqCoeff K μ μ' :) hm hu (sumInProof K μ' ht :) :) :)

include pf pl

theorem starIdentity (hF : TotalDegreeMatrixCondition Γ F) (hz : MatrixMvPolynomialCondition Γ fun a (u : Fin (e a) × elimInr (s a) (N a)) => z a u.1 u.2)
    (hm : MatrixMvPolynomialCondition Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (instMulActionInProof Y (F a)) = Y u.1 u.2 := by
  refine polynomialEqMatrix K (fractionRingSubring K hN) (fractionRingSubring K hN) fun Δ σ μ Y hY => algebraicIndependentElim K (pYImpl K μ (submoduleZMod_12 K (fractionRingSubring K hN) (fractionRingSubring K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (oneLtValuation K μ hs :) (oneLtValuation K μ hN :)).2 _ (pPImpl K μ hF :)).1 Y hY).2
  have M := renameEqCoeff K μ μ'
  refine eq K (starIdentity_4 K (pYImpl K M (fractionRingSubring K he) :) fun Ξ ρ μ'' t ht => ?_) (pAImpl K μ' hY hu :)
  have M' := renameEqCoeff K M μ''
  have hA' := pPImpl K (renameEqCoeff K μ' μ'' :) hA
  exact (evalGtIdentity K (e2 K M' hm (sumInProof K μ'' hu :) ht :)
    (((pf.1 Ξ _ (pYImpl K M' (elimInrGt K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include memSupportIffCoeffSum

theorem aevalIdentity_8 (hc : PrimrecPredEncCondition Γ c) (hZImpl : TotalDegreeCondition Γ Z) (hF : TotalDegreeMatrixCondition Γ F) (hz : MatrixMvPolynomialCondition Γ fun a (u : Fin (e a) × elimInr (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : Dt Γ l) :
    MatrixPderivGtNotAndCases Γ fun a => SubalgebraCondition (Z a) (e a) (elimInProof_7 (c a) fun t => evalEqUniv (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : filterInProof Γ fun a t => evalEqUniv (F a) (z a t) := mulIdentity_5 K (G := fun a t => evalEqUniv (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (oneLtValuation K μ hs :) (oneLtValuation K μ hN :)).2 _ (pPImpl K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (fractionRingSubring K hN)).1 l hl
  exact (memSupportIffCoeffSum.2.1 Γ _ (derivationGtGt_2 K (fractionRingSubring K he) (submoduleZMod_12 K (derivationGt K (fractionRingSubring K he) hc) (derivationGt K (fractionRingSubring K hN) hc))) N _ hN
    ((pf.2 Γ _ (fractionRingSubring K he) N _ hN hG).2 c hc) Z e _ hZImpl he (((pf.1 Γ _ (fractionRingSubring K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem algebIdentity (hc : PrimrecPredEncCondition Γ c) (hZImpl : TotalDegreeCondition Γ Z) (hF : TotalDegreeMatrixCondition Γ F) : MatrixPderivGtNotAndCases Γ fun a => CoeffMatrixCondition (Z a) (c a) (e a) (F a) := by
  unfold CoeffMatrixCondition
  refine analyticAtGtPolynomial K ((memSupportIffCoeffSum.1 Γ _ (elimInrGt K hs hN)).2 Z F e hZImpl hF he).1 (inlInProof K (elimInrGt K hs hN) (fractionRingSubring K he) fun Δ σ μ z hz =>
    inlInProof K (pYImpl K μ (fractionRingSubring K he) :) (pYImpl K μ (submoduleZMod_12 K (fractionRingSubring K hN) (fractionRingSubring K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := renameEqCoeff K μ μ'
  have hz' := pV K μ' hz
  have a1 := ackMembership K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (oneLtValuation K M hs :) (oneLtValuation K M hN :) (oneLtValuation K M he :) (pS K M hZImpl :) hz' hm
  have a2 := starIdentity K pf pl (z := fun b => z (τ b)) (oneLtValuation K M hs :) (oneLtValuation K M hN :) (oneLtValuation K M he :) (pPImpl K M hF :) hz' hm
  refine analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 (algebraicIndependentElim K (pYImpl K M (fractionRingSubring K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := renameEqCoeff K M μ''
  exact (aevalIdentity_8 K memSupportIffCoeffSum pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (oneLtValuation K M' hs :) (oneLtValuation K M' hN :) (oneLtValuation K M' he :)
    (oneLtValuation K M' hc :) (pS K M' hZImpl :) (pPImpl K M' hF :) (pV K μ'' hz' :) hl :)

end euclideanSpace

theorem algebIdentityMap_2 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → InrGtCondition_5 :=
  fun f memSupportIffCoeffSum pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (euclideanSpace.algebIdentity f.toSchemeBranchSmoothCurveIntegralData memSupportIffCoeffSum pf pl hs hN he hk ((memSupportIffCoeffSum.1 Γ _ (fractionRingSubring f.toSchemeBranchSmoothCurveIntegralData hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end ProjectiveVarieties.E
