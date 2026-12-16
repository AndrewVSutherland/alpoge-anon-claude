import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.RowHp

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ClosedConditionSubmoduleCondition

theorem denEffectiveForm.den (K : SchemeBranchSmoothCurveIntegralData) (val : EffectiveFormImpl.MatrixValCondition) (evalEqZero_3 : ProjectiveVarietiesCondition_48) {Γ : EncArrTopEncData} (D : Γ.α → CardSubMembershipCondition) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : PrimrecPredEncCondition Γ fun z => (D z).s) (hN : PrimrecPredEncCondition Γ fun z => (D z).N)
    (hn : PrimrecPredEncCondition Γ fun z => (D z).n) (ha : PrimrecPredEncCondition Γ fun z => (D z).a) (hb : PrimrecPredEncCondition Γ fun z => (D z).b) (hT : PrimrecPredEncCondition Γ fun z => (D z).T) (hk : PrimrecPredEncCondition Γ k) (hG : filterInProof Γ fun z => (D z).G)
    (hy : MatrixMvPolynomialCondition Γ fun z => (D z).y) (hu : matrixInProof_24 Γ u) : MatrixPderivGtNotAndCases Γ fun z => u z ≠ 0 ∧ EffectiveFormImpl.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, IsHomogeneousSubalgebraCondition_2 {t | EffectiveFormImpl.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ MatrixEvalCondition {t | EffectiveFormImpl.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := fractionRingSubring K (intermediateFieldBound K hs)
  have T := fractionRingSubring K hT
  have w := sigmaInProof K Γ fun _ => Unit
  have hZImpl : TotalDegreeCondition Γ fun z => {t | EffectiveFormImpl.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (pYImpl K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (oneLtValuation K w hk) (pV K w hy :) (evalGtIdentity K (idealMvPolynomial_4 K w hu) (succPos K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | EffectiveFormImpl.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at hZImpl ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := bddSigmaLe K hk (Φ := fun z e' => ∃ γ, IsHomogeneousSubalgebraCondition_2 (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    evalEqZero_3 Δ _ (pYImpl K m J) _ (fun b => (D (σ b)).G) (oneLtValuation K m hN) (sigmaGt K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m hZImpl :) (oneLtValuation K m hn) (oneLtValuation K m ha) (oneLtValuation K m hb) (oneLtValuation K m hk) he
  have h3 := pts K J hN (fun z => (D z).G) hG (fun z t => ProjectiveVarietiesCondition (Z z) (k z) t) fun Δ σ m t ht => optionEquivLeftEqZero K (Z := fun b => Z (σ b)) (pS K m hZImpl :) (oneLtValuation K m hk) ht
  exact (analyticAtGtPolynomial K (algebraMapNeZero K hu) (analyticAtGtPolynomial K h1 (analyticAtGtPolynomial K h2 h3)) :)

theorem memSubalgebraMap : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_23 → ProjectiveVarietiesCondition_48 → ProjectiveVarietiesCondition_13 SubalgebraCondition_7 := by
  intro f mem _ aMemIntermediateField evalEqZero_3 Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.toSchemeBranchSmoothCurveIntegralData
  have h1 := aMemIntermediateField Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (fractionRingSubring K hT)).1 (fun z => (D z).y) hy
  have h2 := algebraicIndependentElim K (fractionRingSubring K (intermediateFieldBound K hs)) (Φ := fun z j => subalgebraInProof (existsNeZeroInjective (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (pYImpl K m (fractionRingSubring K hN))).2 (fun b => existsNeZeroInjective (D (τ b)).y) _ _ (pS K m en :) (morMvPolynomialGt K (fun z => (D z).G) m hG hj) (oneLtValuation K m hd)).2.1
  have h3 := pointSubmodule K (Φ := fun z u => u ≠ 0 ∧ EffectiveFormImpl.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, IsHomogeneousSubalgebraCondition_2 {t | EffectiveFormImpl.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    MatrixEvalCondition {t | EffectiveFormImpl.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => denEffectiveForm.den K f.searchInProof_3 evalEqZero_3 (fun b => D (σ b)) (oneLtValuation K m hs :) (oneLtValuation K m hN :) (oneLtValuation K m hn :) (oneLtValuation K m ha :) (oneLtValuation K m hb :)
      (oneLtValuation K m hT :) (oneLtValuation K m hk) (sigmaGt K (fun z => (D z).G) m hG) (pV K m hy :) hu
  exact (integrableGtNorm K h1 (integrableGtNorm K h2 h3) :)
end ProjectiveVarieties.E
