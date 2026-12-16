import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false

noncomputable section

open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

namespace ProjectiveVarieties.E

attribute [local irreducible] CoeffMatrixCondition MatrixAlgCondition CardSubMembershipCondition.MatrixMvPolynomialMatrixZeroLocus ValConditionCondition EffectiveFormInjectiveCondition_2

theorem centerInvariant_5.centerInvariant (K : SchemeBranchSmoothCurveIntegralData) (ge : ProjectiveVarietiesCondition_23) (go : InrGtCondition_5) (finsuppAntidiagIffDegree : InrGtCondition_4) (R : ℕ → Prop)
    (hR : ∀ (Γ : EncArrTopEncData) (b : Γ.α → ℕ), PrimrecPredEncCondition Γ b → MatrixPderivGtNotAndCases Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : EncArrTopEncData) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PrimrecPredEncCondition Γ T → PrimrecPredEncCondition Γ E → PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ p →
      MatrixMvPolynomialCondition Γ y → MatrixMvPolynomialCondition Γ τ → MatrixPderivGtNotAndCases Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    ProjectiveVarietiesCondition_13 fun D k E => 0 < D.a ∧ R D.b → D.MatrixMvPolynomialMatrixZeroLocus k → CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ MatrixAlgCondition k (inrGt_2 D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : MatrixPderivGtNotAndCases Γ fun z => 0 < (D z).a ∧ R (D z).b := analyticAtGtPolynomial K (normLeHouse K (coeffEqSupport 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (subGt_4 K hN (addGt_3 K hn (coeffEqSupport 1))) hG hy hg
  have h5 : ∀ (Θ : EncArrTopEncData) (σ : Θ.α → Γ.α), EncPrimrecCondition Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), PrimrecPredEncCondition Θ p → MatrixMvPolynomialCondition Θ τ → MatrixPderivGtNotAndCases Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ MatrixAlgCondition (k (σ c)) (inrGt_2 (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : EncPrimrecCondition (Γ.ixImpl fun z => Fin ((D z).s + 1)) (Θ.ixImpl fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (renameEqCoeff K m (sigmaInProof_2 K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (morMatrixGt K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : filterInProof Θ fun c => (D (σ c)).G := (pPImpl K m' hG :)
    have g2 : MatrixMvPolynomialCondition Θ fun c => (D (σ c)).y := (pV K m hy :)
    have continuousLinearMapInProof : MatrixMvPolynomialCondition Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (pV K m hg :)
    exact analyticAtGtPolynomial K (hQ Θ _ _ _ p _ τ (oneLtValuation K m hT) (oneLtValuation K m hE) (oneLtValuation K m hk) hp g2 hτ)
      (finsuppAntidiagIffDegree Θ (fun c => D (σ c)) (fun c => k (σ c)) (oneLtValuation K m hs) (oneLtValuation K m hN) (oneLtValuation K m hn) (oneLtValuation K m hd) (oneLtValuation K m ha) (oneLtValuation K m hb)
        (oneLtValuation K m he) (oneLtValuation K m hT) (oneLtValuation K m hk) g1 g2 continuousLinearMapInProof p τ hp hτ)
  have h4 : MatrixPderivGtNotAndCases Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ MatrixAlgCondition (k z) (inrGt_2 (D z).G) (D z).y τ :=
    bddSigmaLe K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ MatrixAlgCondition (k z) (inrGt_2 (D z).G) (D z).y τ)
      fun Δ σ m p hp => nodeInProof K (fractionRingSubring K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        MatrixAlgCondition (k (σ b)) (inrGt_2 (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (renameEqCoeff K m m') (fun c => p (σ' c)) τ (oneLtValuation K m' hp) hτ
  exact integrableGtNorm K h1 (integrableGtNorm K h2 (integrableGtNorm K h3 h4))

theorem centerInvariantLeZeroMap : LogPairUnpairMoreSearchData → ProjectiveVarietiesCondition_23 → InrGtCondition_5 → InrGtCondition_4 → ProjectiveVarietiesCondition_13 InrGtCondition_2 ∧ (ProjectiveVarietiesCondition_41 → ProjectiveVarietiesCondition_13 InrGtCondition_3) := fun f ge go finsuppAntidiagIffDegree =>
  ⟨centerInvariant_5.centerInvariant f.toSchemeBranchSmoothCurveIntegralData ge go finsuppAntidiagIffDegree (· = 0) (fun _ _ h => continuousAtGt (normLeHouse f.toSchemeBranchSmoothCurveIntegralData h (coeffEqSupport 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => ValConditionCondition E k y τ) fun Γ _ E b p y τ hT => f.searchInProof_7 Γ _ (fractionRingSubring f.toSchemeBranchSmoothCurveIntegralData hT) E b p y τ,
    fun t => centerInvariant_5.centerInvariant f.toSchemeBranchSmoothCurveIntegralData ge go finsuppAntidiagIffDegree (0 < ·) (fun _ _ h => normLeHouse f.toSchemeBranchSmoothCurveIntegralData (coeffEqSupport 1) h)
      (fun _ _ E k y τ => EffectiveFormInjectiveCondition_2 E k y τ) fun Γ _ E b p y τ hT => t Γ _ (fractionRingSubring f.toSchemeBranchSmoothCurveIntegralData hT) E b p y τ⟩

end ProjectiveVarieties.E
