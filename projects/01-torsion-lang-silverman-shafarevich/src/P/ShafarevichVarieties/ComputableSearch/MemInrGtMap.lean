import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.RowHp

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ClosedConditionSubmoduleCondition

theorem ClosedConditionSubmoduleCondition.degreeEqPow (K : SchemeBranchSmoothCurveIntegralData) (mem : MvPolynomialCoeffCondition) (mNePolynomial : MatrixMvPolynomialCondition_4) (inrGt_2 : FilterInrGtCondition) (can : ProjectiveVarietiesCondition_43) (contDiffAtInProof_2 : ProjectiveVarietiesCondition_24) {Γ : EncArrTopEncData} (D : Γ.α → CardSubMembershipCondition) {e : Γ.α → ℕ} (hs : PrimrecPredEncCondition Γ fun z => (D z).s)
    (hN : PrimrecPredEncCondition Γ fun z => (D z).N) (hn : PrimrecPredEncCondition Γ fun z => (D z).n) (hd : PrimrecPredEncCondition Γ fun z => (D z).d) (ha : PrimrecPredEncCondition Γ fun z => (D z).a) (hb : PrimrecPredEncCondition Γ fun z => (D z).b) (he : PrimrecPredEncCondition Γ e)
    (hG : filterInProof Γ fun z => (D z).G) : MatrixPderivGtNotAndCases Γ fun z => IsHomogeneousSubalgebraCondition (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := fractionRingSubring K (intermediateFieldBound K hs)
  have V := fractionRingSubring K hN
  have c := subGt_4 K hN (intermediateFieldBound K hn)
  have s := contDiffAtInProof_2 Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := analyticAtGtPolynomial K (normLeHouse K (coeffEqSupport 1) hd) (normLeHouse K (intermediateFieldBound K hn) hN)
  have h2 := algebraicIndependentElim K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (pYImpl K m V)).2 (fun _ => Set.univ) _ _ (univMembership_8 K Θ) (morMvPolynomialGt K (fun z => (D z).G) m hG hj) (oneLtValuation K m hd)).2.2.1
  have h3 := ((inrGt_2 Γ _ _ hs hN).2 _ ((inrGt_2 Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (mNePolynomial.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := algebraicIndependentElim K V (Φ := fun z l => SubalgebraCondition Set.univ (e z) (elimInProof_7 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (mNePolynomial.1 Θ _ (pYImpl K m V)).1 l hl
    exact mem.2.1 Θ _ (pYImpl K m (derivationGtGt_2 K J (submoduleZMod_12 K (derivationGt K J c) (derivationGt K V c)))) _ (fun b => elimInProof_7 ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (oneLtValuation K m hN)
      (sigmaGt K (fun z => elimInProof_7 ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (univMembership_8 K Θ) (oneLtValuation K m he) (((mNePolynomial.1 Θ _ (pYImpl K m V)).2.2.1 _ _ x x).2.2.2.1 _ (oneLtValuation K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (analyticAtGtPolynomial K h1 (analyticAtGtPolynomial K h2 (analyticAtGtPolynomial K h3 (analyticAtGtPolynomial K s.1 (analyticAtGtPolynomial K s.2 (integrableGtNorm K h4 h5))))) :)

theorem memInrGtMap : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → ProjectiveVarietiesCondition_43 → ProjectiveVarietiesCondition_24 → ProjectiveVarietiesCondition_23 := by
  intro f mem mNePolynomial inrGt_2 can contDiffAtInProof_2 Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.toSchemeBranchSmoothCurveIntegralData
  exact mvPolynomialUnivLe K hk (Φ := fun z e => IsHomogeneousSubalgebraCondition (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => ClosedConditionSubmoduleCondition.degreeEqPow K mem mNePolynomial inrGt_2 can contDiffAtInProof_2 (fun b => D (σ b)) (oneLtValuation K m hs :) (oneLtValuation K m hN :)
    (oneLtValuation K m hn :) (oneLtValuation K m hd :) (oneLtValuation K m ha :) (oneLtValuation K m hb :) he (sigmaGt K (fun z => (D z).G) m hG)
end ProjectiveVarieties.E
