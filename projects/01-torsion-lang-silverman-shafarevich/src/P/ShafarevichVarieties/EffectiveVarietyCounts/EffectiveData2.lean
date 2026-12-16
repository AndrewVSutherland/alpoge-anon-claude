import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.ComputableSearch.MorHl
import P.ShafarevichVarieties.ComputableSearch.RowHp

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ProjectiveVarieties.E
attribute [local irreducible] EvalSubalgebraConditionCondition TotalDegreeEvalCondition IsHomogeneousEvalCondition_6 EffectiveFormCondition_3 SubalgebraEffectiveFormCondition SubalgebraCondition subalgebraInProof elimInProof_7 existsNeZeroInjective TotalDegreeMatrixCondition matrixInProof_24 MatrixPderivGtNotAndCases Dt PrimrecPrimrecRelCondition EncPrimrecCondition

theorem effectiveData_3 : EffectiveData → ProjectiveVarietiesCondition_40 → ProjectiveVarietiesCondition_49 → ProjectiveVarietiesCondition_27 → ProjectiveVarietiesCondition_13 IsHomogeneousCondition_4 := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : SchemeBranchSmoothCurveIntegralData := o.toLogPairUnpairMoreSearchData.toSchemeBranchSmoothCurveIntegralData
  have y := fractionRingSubring K hN
  have s1 : PrimrecPredEncCondition Γ fun z => (D z).s + 1 := addGt_3 K hs (coeffEqSupport 1)
  have n1 : PrimrecPredEncCondition Γ fun z => (D z).n + 1 := addGt_3 K hn (coeffEqSupport 1)
  have hc : PrimrecPredEncCondition Γ fun z => (D z).N - ((D z).n + 1) := subGt_4 K hN n1
  have fromRowsEqMul := fractionRingSubring K s1
  have aevalIff_5 := fractionRingSubring K hT
  have a1 := analyticAtGtPolynomial K (normLeHouse K (coeffEqSupport 1) ha) (normLeHouse K n1 hN)
  have sz := (o.effectiveInProof_4.1 Γ _ aevalIff_5).1 (fun z => (D z).y) hy
  have m := sigmaInProof_2 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b hZImpl hb => (o.effectiveInProof_4.1 (Γ.ixImpl fun z => Fin ((D z).s + 1)) _ (pYImpl K m y)).2 Z (fun z => (D z.1).G z.2) b hZImpl hG hb
  have a2 := natGt K fromRowsEqMul (q (fun _ => Set.univ) (fun z => (D z.1).d) (CardMvPolynomialCondition_2.univMembership_4 K _) (oneLtValuation K m hd :)).2.2.1
  have a3 := ClosedConditionSubmoduleCondition.mvPolynomialUnivLe K hk (Φ := fun z e => EvalSubalgebraConditionCondition ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e heImpl =>
    (o.effectiveInProof_9 Δ _ (pYImpl K c fromRowsEqMul) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (oneLtValuation K c hN :) (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (oneLtValuation K c hc :) (oneLtValuation K c hd :) heImpl).1
  have g := gt Γ _ fromRowsEqMul (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have a4Impl := (g k hn hd ha hk).1
  have ackBound_2 := (g (fun z => (D z).e) hn hd ha he).2
  have ackBound_3 := natGt K fromRowsEqMul (q (fun z => existsNeZeroInjective (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ existsNeZeroInjective (D z).y}) sz :) (oneLtValuation K m he :)).2.1
  have sg := (o.effectiveInProof_3.2 Γ _ fromRowsEqMul (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have mvPowerSeries_4 := derivationGtGt_2 K fromRowsEqMul (submoduleZMod_12 K (derivationGt K fromRowsEqMul hc) (derivationGt K y hc))
  have a7 := algebraicIndependentElim K y (Φ := fun z l => SubalgebraCondition (existsNeZeroInjective (D z).y) (D z).e (elimInProof_7 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.effectiveInProof_3.1 Δ _ (pYImpl K c y)
    have x := p.1 l hl
    exact o.effectiveInProof_4.2.1 Δ _ (pYImpl K c mvPowerSeries_4) (fun b => (D (σ b)).N) (fun b => elimInProof_7 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (oneLtValuation K c hN :)
      (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := fun z => elimInProof_7 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => existsNeZeroInjective (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ existsNeZeroInjective (D z).y}) sz :) (oneLtValuation K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (oneLtValuation K c he :))
  have ackBound_5 := bddSigmaLe K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, EffectiveFormCondition_3 (E z) (k z) (D z).y τ ∧ SubalgebraEffectiveFormCondition (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => nodeInProof K (fractionRingSubring K hp) (Φ := fun b τ => EffectiveFormCondition_3 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      SubalgebraEffectiveFormCondition (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := renameEqCoeff K c c'
      have v := pV K u (x := fun z => (D z).y) hy
      have p' := oneLtValuation K c' hp
      exact analyticAtGtPolynomial K (ce Θ _ (pYImpl K u aevalIff_5) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (oneLtValuation K u hE :)
        (oneLtValuation K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (oneLtValuation K u hs :) (oneLtValuation K u hN :) (oneLtValuation K u hn :) (oneLtValuation K u hd :)
        (oneLtValuation K u ha :) (oneLtValuation K u hb :) (oneLtValuation K u he :) (oneLtValuation K u hT :) (oneLtValuation K u hk :) (CardMvPolynomialCondition_2.morMvPolynomialGt K u (G := fun z => (D z).G) hG :) v
        (pV K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact continuousAtGt (integrableGtNorm K a1 (integrableGtNorm K a2 (integrableGtNorm K a3 (integrableGtNorm K a4Impl (integrableGtNorm K ackBound_2 (integrableGtNorm K (analyticAtGtPolynomial K ackBound_3 a7) ackBound_5)))))) fun _ => Iff.rfl
end ProjectiveVarieties.C
