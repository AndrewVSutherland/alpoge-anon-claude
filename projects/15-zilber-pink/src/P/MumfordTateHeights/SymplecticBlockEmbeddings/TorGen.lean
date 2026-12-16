import P.MumfordTateHeights.SymplecticBlockEmbeddings.SubmoduleSubmoduleIdeal
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Submodule3
import P.MumfordTateHeights.SymplecticBlockEmbeddings.SubsemiringDepEqCast
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Submodule2

set_option autoImplicit false
namespace PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
open PureShimura ValInvImpTheory SymplecticEmbeddings BinaryPolynomialImpl
open SiegelModularVarieties (idealMvPowerSeries_2)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem submoduleInProof_35.up (h : submoduleInProof_35 j R P) (e : j ≤ k := by decide) : inlInr_2 (A k R) P := h.imp fun _ h => ⟨ValInvImpTheory.up h.1 e, h.2⟩
theorem inlInr_2.le (h : inlInr_2 R P) (e : R ≤ R') : inlInr_2 R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem mulLePow_15 {F : ℕ → ℕ} (g : submoduleCompletion F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← addIdentity_4]
    exact (g.le _).trans (g.mono i)
theorem cardEqAdd (g : ℕ) : Fintype.card (idealMvPowerSeries_2 g) = g + g := by simp
theorem submoduleInProof_218 {S : EvenAevalIdentityValuationData} (f : AddSubgroupDiffDifferentiableData S) (sg : AnalyticAtFderivCondition) (B : ContainsSpecialLinearImpl R) {D : Dt} {g : ℕ} (n : D.n ≤ R) (d : (isKillingDistinct D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : submoduleInProof_35 60 R (binaryPolynomialPrime S D g) := by
  obtain ⟨a2, l1, l2Impl, -, -, -, -, -, -, s3Impl, -, -, a3, dbImpl, c2, f1⟩ := f.elimMono
  obtain ⟨addBound_3, dimInProof_2, coeffIffRange, -, submoduleInProof_36, univPiFinset, elimMono, -⟩ := f.xs
  have tendstoGtAtTop := hMap_21.subringEqValuationSubring l1
  have r1 := hMap_21.rulesMatrix l1 addBound_3
  have i : Fintype.card (idealMvPowerSeries_2 g) ≤ A 1 R := (cardEqAdd g).trans_le (ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 h) (ValInvImpTheory.powIdentity_2 h))
  have G : 4 * Fintype.card (idealMvPowerSeries_2 g) ≤ A 2 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) i
  have z := sg _ _ (ValInvImpTheory.factorialBound B) G
  rw [addIdentity_4] at z
  have B' := ValInvImpTheory.factorialBound (j := 9 + 2) B
  have := submoduleInProof_379 (ValInvImpTheory.factorialBound (j := 20) B') l1 elimMono r1 (hMap_21.negMulNegNegMul (hMap_21.relativeInequalityAtMono l1)) rfl (ValInvImpTheory.powIdentity_2 (ValInvImpTheory.up G))
    (subgroupInProof_12.submoduleInProof_507 B' l1 dimInProof_2 tendstoGtAtTop r1 D (ValInvImpTheory.up i)).up (MvPolynomialTotalDegreeCondition_6.posGramMap B' a2 l1 addBound_3 dimInProof_2 tendstoGtAtTop r1 D z.io (ValInvImpTheory.powIdentity_2 n) (ValInvImpTheory.powIdentity_2 d))
    (submoduleFactorialBound B' l1 tendstoGtAtTop r1 (hMap_21.relativeInequalityAtMono l1) D z.io).up (CastNeOneIsOpenSphereTheory.sepResMap B' r1 (B2Impl.existsMvPolynomialTotalDegree IntegralAffineCharts.ProjectiveVarietiesCondition_5.mulEqSubring) valuationSubringNormIdentity D z.io).up
    (FactPrimeTwoIntroLeftTheory.submoduleSubmoduleIdeal B' a3 univPiFinset coeffIffRange submoduleInProof_36 r1 S D z).up (submoduleInProof_449 B' l1 l2Impl s3Impl z) (submoduleSubmoduleElim B' l1 l2Impl dbImpl c2 f1 z).up
  exact this.imp fun _ h => ⟨ValInvImpTheory.up (h.1.trans_eq (addIdentity_4.trans addIdentity_4)), h.2⟩
theorem aevalEqSpan {S : EvenAevalIdentityValuationData} (f : AddSubgroupDiffDifferentiableData S) (sg : AnalyticAtFderivCondition) (B : ContainsSpecialLinearImpl R) {g : ℕ} (h : g ≤ R) : submoduleInProof_35 45 R (binaryPolynomialSubmodule g) := by
  obtain ⟨-, l1, l2Impl, logLeMul, addBound_3, dimInProof_3, dimInProof_2, dimInProof_5, mulVecLinArithmeticAction, -, -, a1, -, dbImpl, c2, f1⟩ := f.elimMono
  have G : subgroupInProof_4 g ≤ A 3 R := by
    rw [subgroupInProof_4, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, cardEqAdd]
    exact ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 h) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 h) (ValInvImpTheory.powIdentity_2 h)) (ValInvImpTheory.coeffEqSupport B (by simp)))
  exact (submoduleSubmoduleElim_2 (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound B)) l1 l2Impl logLeMul addBound_3 dimInProof_3 dimInProof_2 dimInProof_5 mulVecLinArithmeticAction a1 dbImpl c2 f1 (sg _ _ (ValInvImpTheory.factorialBound B) (ValInvImpTheory.powIdentity_2 h)) (sg _ _ (ValInvImpTheory.factorialBound B) G)).imp
    fun _ h => ⟨ValInvImpTheory.up (h.1.trans_eq (addIdentity_4.trans addIdentity_4)), h.2⟩

theorem baseElimMono (kf : K.ContainsSpecialLinearNcardCondition) (normedFieldEqNorm : AddBoundEvalGtCondition) (sg : AnalyticAtFderivCondition) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (f : AddSubgroupDiffDifferentiableData S) (grImpl : submoduleCompletion F) (lc : SubgroupEquivSubCondition.FrameConditionCondition F) :
    ContainsSpecialLinearCondition_17 S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, l2Impl, -, -, -, -, -, -, -, base, a1, -, dbImpl, c2, f1⟩ := f.elimMono
  obtain ⟨addBound_3, dimInProof_2, -, t1, submoduleInProof_36, -, -, addBoundLieClosure_2, gen⟩ := f.xs
  obtain ⟨natDegreeBound, ne, oneLtValuation, chartAtEqFderiv, fullCondition_65, submoduleBound_3, log, fullCondition_66, powMemIdeal, mk, x⟩ := f.e
  have n := i.sz.1
  have d := detBound B i.sz
  obtain ⟨gam_2, t, tor⟩ := subringInProof_7.subsemiringDepEqCast B natDegreeBound ne oneLtValuation chartAtEqFderiv fullCondition_65 submoduleBound_3 x kf normedFieldEqNorm a2 log fullCondition_66 powMemIdeal mk haveICharZeroOfInjectiveAlgebraMap valuationSubringNormIdentity (idealMvPolynomial_6.mprInProof a2) addBoundLieClosure_2 gen i e
  obtain ⟨subalgebraMatrixOfReal, e₀, mvPolynomialSubring⟩ := e.1
  obtain ⟨c₀, c₁, injectiveIdentity⟩ : submoduleInProof_35 5 R (binaryPolynomialPrime_2 D) := ⟨_, ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.traceEqZero B (ValInvImpTheory.powIdentity_2 n)) (ValInvImpTheory.ad B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.powIdentity_2 n) (ValInvImpTheory.coeffEqSupport B (by decide)))),
    fun y m => let ⟨_, h⟩ := idealMvPolynomial_6.mprInProof a2 D; ⟨(h y m).1, (h y m).2.1, idealMvPolynomial_6.factorialInProof_164 a2 D y m, (h y m).2.2.2⟩⟩
  have re := (preAddBound W.addLeMax_2 a2 addBound_3 dimInProof_2 D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 n) (ValInvImpTheory.coeffEqSupport B (by decide))) (ValInvImpTheory.powIdentity_2 n)) (ValInvImpTheory.coeffEqSupport B (by decide)))
  have B₁ := ValInvImpTheory.factorialBound (j := 60) (ValInvImpTheory.factorialBound (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => ValInvImpTheory.powIdentity_2 (ValInvImpTheory.powIdentity_2 h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (ValInvImpTheory.powIdentity_2 h).trans (grImpl.le _)
  have B₀ : ContainsSpecialLinearImpl _ := v (ValInvImpTheory.factorialBound B₁)
  obtain ⟨isAdicCompleteIdeal_2, a₀, differentiableOnIdentity⟩ := Ab.submoduleInProof_395 B₀ l1 l2Impl base a1 dbImpl c2 f1 addBound_3 dimInProof_2 t1 valuationSubringNormIdentity submoduleInProof_36 gen injectiveIdentity re mvPolynomialSubring tor (intermediateFieldAlgebraicNumbers_2.intermediateFieldPos_3 valuationSubringNormIdentity gen tor)
    (fun g h => submoduleInProof_218 f sg (ValInvImpTheory.factorialBound B) (ValInvImpTheory.powIdentity_2 n) (ValInvImpTheory.up d) (h.trans r)) (fun g h => inlInr_2.le (aevalEqSpan f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (idealMvPowerSeries_2 g) c₀ _ (ValInvImpTheory.factorialBound B₁) (u (ValInvImpTheory.powIdentity_2 n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (ValInvImpTheory.powIdentity_2 (i.sz.2 a b c))) ((cardEqAdd g).trans_le (ValInvImpTheory.ad B₁ (ValInvImpTheory.powIdentity_2 h) (ValInvImpTheory.powIdentity_2 h))) (u (ValInvImpTheory.up c₁))
      ⟨_, D.mem⟩) (v (ValInvImpTheory.powIdentity_2 le_rfl)) (v (u (ValInvImpTheory.powIdentity_2 e₀))) (v (u t)) (v (u t)) (v (u (ValInvImpTheory.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, hNHN'le injectiveIdentity mvPolynomialSubring (addBound_405 valuationSubringNormIdentity injectiveIdentity tor) differentiableOnIdentity⟩
  · have n := v (u (ValInvImpTheory.powIdentity_2 n))
    have c := v (u (ValInvImpTheory.up c₁))
    exact ValInvImpTheory.ad (j := 35) B₀ (ValInvImpTheory.ad B₀ (ValInvImpTheory.ad B₀ (ValInvImpTheory.evalGtIdentity B₀ (ValInvImpTheory.coeffEqSupport B₀ (by decide)) (ValInvImpTheory.evalGtIdentity B₀ (ValInvImpTheory.evalGtIdentity B₀ (ValInvImpTheory.traceEqZero B₀ (ValInvImpTheory.powIdentity_2 n)) (ValInvImpTheory.finrankEqSubmodule B₀ (ValInvImpTheory.ad B₀ (ValInvImpTheory.evalGtIdentity B₀ (ValInvImpTheory.finrankEqSubmodule B₀ (ValInvImpTheory.powIdentity_2 c)
      (ValInvImpTheory.coeffEqSupport B₀ (by decide))) (ValInvImpTheory.powIdentity_2 n)) (ValInvImpTheory.coeffEqSupport B₀ (by decide))) (ValInvImpTheory.powIdentity_2 n))) (ValInvImpTheory.powIdentity_2 (v (u (ValInvImpTheory.up d)))))) (ValInvImpTheory.evalGtIdentity B₀ (ValInvImpTheory.coeffEqSupport B₀ (by decide))
        (ValInvImpTheory.powIdentity_2 (v (u t))))) (ValInvImpTheory.powIdentity_2 (v (u (ValInvImpTheory.powIdentity_2 e₀))))) (ValInvImpTheory.up a₀)
  · rw [addIdentity_4, addIdentity_4]
    refine (mulLePow_15 grImpl 4 _).trans ((grImpl.mono.iterate 4 (grImpl.mono ((monotoneIterateOfIdLeLtAckRightLe (by decide)).trans (mulLePow_15 grImpl 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
