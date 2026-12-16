import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsAbsLeAbsSelf
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.LamLeAddLeft

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.B2Impl
open MvPolynomial W V K Matrix NcardLeNcardElimNoneTheory
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16 mvPolynomialLin)
open LtPowSelfAddOneLeExpTheory (dimBound_4)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem submoduleGt_115 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e a b c : ℕ} (_ : e ≤ submoduleInProof_30) (_ : a ≤ submoduleInProof_30) (_ : b ≤ submoduleInProof_30) (_ : c ≤ submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 20 submoduleInProof_30) fun x => coeffEqSign e a b c x := by
  simp only [coeffEqSign, b3Impl, atTopElim]
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
theorem submoduleGtPow_6 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {a b : ℕ} (_ : a ≤ submoduleInProof_30) (_ : b ≤ PureShimuraBounds.A 20 submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 21 submoduleInProof_30) fun x => ((x + 3) ^ a + 1 + x + 2) ^ b := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
end PureShimura.AlgebraicCoordinates.H.B2Impl
namespace PureShimura.AlgebraicCoordinates.H.B2Impl
open MvPolynomial W V K Matrix NcardLeNcardElimNoneTheory
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16 mvPolynomialLin)
open LtPowSelfAddOneLeExpTheory (dimBound_4)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
set_option maxHeartbeats 800000 in
theorem existsSubmodule_20 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (bs : SubringBaseCondition) (colIdentity : ElimMvPolynomialCondition) (pr : InvariantKernel.ClosureRangeCondition) (totalDegreeIffEval : IdealMvPolynomialCondition_14) (analyticAtGtPolynomial : SummableAnalyticAtCondition) {n : ℕ} (h0 : n ≤ submoduleInProof_30)
    (mapDomainEqDegree : ∀ e ≤ n, ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : TendstoFilterCondition_2 => h e) c) (ch : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : AlgebraicCoordinates.ValuationSubringOverCondition_4 => h n) c)
    (ratFuncEqTop : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : SubringElimCondition => h n) c) (logLeNatAbs : ∀ e ≤ n, ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : LogCondition_5 => h e (e + 2)) c) :
    ∃ c ≤ PureShimuraBounds.A 21 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : H.FrameCardCondition => h n) c := by
  classical
  obtain ⟨c₁, s₁, ch⟩ := ch
  obtain ⟨c₃, s₃, ratFuncEqTop⟩ := ratFuncEqTop
  choose! c₂ s₂ mapDomainEqDegree using mapDomainEqDegree
  choose! c₄ s₄ logLeNatAbs using logLeNatAbs
  replace ch := fun D => ch D
  replace ratFuncEqTop := fun D => ratFuncEqTop D
  obtain ⟨diagonalInProof_6, s₅, h₅⟩ : ∃ c ≤ PureShimuraBounds.A 20 submoduleInProof_30, ∀ e ≤ n, ∀ x : ℝ, x ≥ 0 → |coeffEqSign e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c :=
    ⟨_, le_rfl, fun e l => submoduleGt_115 factorialBoundIdentity (l.trans h0) (s₂ e l) s₃ (s₄ e l)⟩
  obtain ⟨c, s₆, h₆, l₁⟩ : ∃ c ≤ PureShimuraBounds.A 21 submoduleInProof_30, (∀ x : ℝ, x ≥ 0 → |((x + 3) ^ c₁ + 1 + x + 2) ^ diagonalInProof_6| ≤ (x + 2) ^ c) ∧ c₁ ≤ c :=
    ⟨_, le_rfl, submoduleGtPow_6 factorialBoundIdentity s₁ s₅, PureShimuraBounds.ValInvImpTheory.powIdentity_2 s₁⟩
  refine ⟨c, s₆, fun D r M w z Δ hn hM E β lam B constantZeroImpl ⟨l1, analyticAtInProof, S, l2Impl, expLeNorm⟩ => ?_⟩
  have en : existsFderivContDiff D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₁ s₂ s₃ s₄ s₅ s₆ h0 factorialBoundIdentity
  obtain ⟨cd, cc⟩ := ex colIdentity l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, hZModIdentity_16, hDistBound_14, derivationMatrixGt⟩, p1, p2, p3Impl, primrecGtPair, evalEqFderiv⟩, ⟨h, -, -, primrecGt⟩, d₂, hAdjoinSimple, hPowIdentity_165, hDistEqBy_18⟩ := ch D r M w z Δ hn hM E β lam
    B constantZeroImpl ⟨l1, analyticAtInProof, S, ⟨l2Impl.1, fun k u => l2Impl.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, expLeNorm⟩ {D.y₀} (by simpa using AutomorphicForms.P.mvPolynomialEqSum)
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      coeffEqSign (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ (c₄ (existsFderivContDiff D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch l2Impl expLeNorm
  obtain ⟨-, M0, -, finsuppStrictBound, wr'⟩ := E.pos
  replace primrecGtPair := primrecGtPair _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, mulVecAddMulVecSmul, baseInProof, powBoundInProof_23⟩ := pNeTotalDegree p2 (fun z => primrecGtPair (by rw [z, map_zero])) p3Impl
  obtain ⟨U, q₀, u1, primrecGtUnpair, wittVector, u4⟩ := mapDomainEqDegree _ en p Y (Y + Y) p0 (mulVecAddMulVecSmul.trans (Nat.cast_le.1 (p1.trans y1Impl))) (by positivity)
    fun μ => ConsInjectiveIffLinearIndependentTheory.mono (baseInProof μ) (by linarith)
  obtain ⟨q, hq⟩ := mvPolynomialIdentity_6 wittVector
  obtain ⟨T, T', t1, t2, t3Impl, univPiFinset⟩ := detEqFromCols U u1 (c := (Y + 2) ^ c₂ (existsFderivContDiff D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast primrecGtUnpair i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have i1Impl : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, aMembership, e1⟩ : ∃ A : Fin (existsFderivContDiff D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ AlgebraicNumbersImpl) ∧ ∀ y, sAImpl z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ sAImpl z A y := fun y => by rw [e1, i1Impl]
  have vAddRingChar : ∀ y ∈ D.X, pderivDivisibility D β (sAImpl z A) y = pderivDivisibility D β s y := fun y m => by
    rw [funext e2, pderivDivisibilityEqDet cc (fun j => (subringInProof_104 E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have ContainsSpecialLinearPtsCondition : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have divisorsImageInr : w * (existsFderivContDiff D + 1) + 1 ≤ Y * (existsFderivContDiff D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have cardInProof_8 : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ existsFderivContDiff D * (Y + 2) ^ c₂ (existsFderivContDiff D) + (Y + (Y + Y) + 2) ^ c₂ (existsFderivContDiff D) := by positivity
  have n2Impl : (0 : ℝ) ≤ Y + (Y * (existsFderivContDiff D + 1) + 1) * (existsFderivContDiff D + 1 + (Y + 2) ^ c₂ (existsFderivContDiff D)) := by positivity
  have up : ∀ k a, k ≤ Y * (existsFderivContDiff D + 1) + 1 → SubmoduleMvPolynomialCondition D.X B₁ k a s → SubmoduleMvPolynomialCondition D.X (b3Impl (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) Y) k a (sAImpl z A) := fun k a l u => by
    have := (mvPolynomialLin _ _ _ _ _ _ k 1 a s (sAImpl z A) one_pos u).1 fun j => impExp (cardGtSum_2 (T j) fun i => (t3Impl j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine dimBound_4 this (le_add_of_nonneg_of_le n1 (add_le_add y1Impl ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace derivationMatrixGt := fun i => up _ _ (Nat.le_add_left _ _) (derivationMatrixGt i)
  replace hDistEqBy_18 := impExp (up _ _ divisorsImageInr hDistEqBy_18) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (vAddRingChar y m)
  have singleMembership : AddSubgroupEncardCondition z A := fun i => univInProof_18 (derivationMatrixGt i) hZModIdentity_16
  have subgroupInProof_16 := subringGtMul_2 lam (subringGtPow (subringPderivDivisibility_2 pr E l1 A) w)
  have rNeEval : ∀ {B d}, PowLePowRightOneLeTwoCondition B d → d ∈ AlgebraicNumbersImpl := fun h => algebraicNumbersMembership_2 ⟨_, h.1⟩
  have b0Impl : 0 ≤ b3Impl (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) Y := add_nonneg n1 n2Impl
  have sz : ∀ j, TotalDegreeCondition (b3Impl (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) Y) (atTopElim (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right n2Impl) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hExistsSingleMembership : Y * (existsFderivContDiff D + 1) + 1 ≤ atTopElim (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have powIdentity_18 : ∀ k ≤ Y * (existsFderivContDiff D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ atTopElim (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [coeffEqSign, show atTopElim (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ (Y : ℝ) = (atTopElim (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ Y : ℕ) by simp [atTopElim]] at hRLeY
  generalize atTopElim (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) c₃ Y = Q at *
  generalize b3Impl (existsFderivContDiff D) (c₂ (existsFderivContDiff D)) Y = B₃ at *
  have rtImpl := fun y (v : mvPolynomialAeval_5 D.X (fun x (o : Option _) => o.elim (lam * pderivDivisibility D β (sAImpl z A) x ^ w) (z x)) y) k (t : AlgebraicNumbersImpl) (o : Option _) f =>
    ratFuncEqTop D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * pderivDivisibility D β (sAImpl z A) x ^ w) (z x)) y singleMembership M0 dvd_rfl f
      (v.evalLePow 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, aMembership j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.subringInProof_4 M (w * 1) fun x => t * z x i := fun t i => subringGtMul_2 t ((mul_one w).symm ▸ E.isHomogeneousIdentity i)
  have g0Impl : ∀ y, mvPolynomialAeval_5 D.X (fun x (o : Option _) => o.elim (lam * pderivDivisibility D β (sAImpl z A) x ^ w) (z x)) y → lam * pderivDivisibility D β (sAImpl z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero analyticAtInProof (pow_ne_zero w (vAddRingChar _ AutomorphicForms.P.mvPolynomialEqSum ▸ right_ne_zero_of_mul (primrecGt _ AutomorphicForms.P.mvPolynomialEqSum ▸ primrecGtPair)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ AutomorphicForms.P.mvPolynomialEqSum))
  have := MonicScaleRootsIffCoeffScaleRootsTheory.countableAlgebraicNumbers
  have := MonicScaleRootsIffCoeffScaleRootsTheory.countableMvPolynomial (Option (Fin r)) AlgebraicNumbersImpl
  obtain ⟨y₀, v₀⟩ : ∃ y, mvPolynomialAeval_5 D.X (fun x (o : Option _) => o.elim (lam * pderivDivisibility D β (sAImpl z A) x ^ w) (z x)) y :=
    cc.matrixVandermondeEq _ (analyticOnNhdGtEval (algebraMap AlgebraicNumbersImpl ℂ) fun o : Option _ => o.rec subgroupInProof_16.1.1 fun i => (E.isHomogeneousIdentity i).1.1)
  obtain ⟨s0, ind, tendstoGtAtTop⟩ := rtImpl y₀ v₀ _ ⟨_, rNeEval hPowIdentity_165⟩ none (subringGtMul_2 _ subgroupInProof_16)
  have al : ∀ i o, SubmoduleMatrixCondition Q (afImpl (sAImpl z A y₀)) (aevalMembership w z β A lam d₁ d₂ i y₀ o) ∧ AdjoinRangeCondition B₃ Q (aevalMembership w z β A lam d₁ d₂ i y₀ o) (afImpl (sAImpl z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := onePosSubring hDistEqBy_18 v₀.1 s0
      exact ⟨algLeCard (tendstoGtAtTop (isIntegralSubfield a)).1 (powIdentity_18 _ divisorsImageInr), a.le le_rfl (divisorsImageInr.trans hExistsSingleMembership)⟩
    · have a := onePosSubring (derivationMatrixGt i) v₀.1 s0
      have b := ((rtImpl y₀ v₀ 1 ⟨_, rNeEval hDistBound_14⟩ (some i) (f1 _ i)).2.2 (isIntegralSubfield a)).1
      rw [pow_one] at a b
      exact ⟨algLeCard b (powIdentity_18 _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans hExistsSingleMembership)⟩
    · exact ⟨algLeCard (subringPolynomial j).1 ((Nat.le_add_left _ _).trans hExistsSingleMembership), (subringPolynomial j).2.le b0Impl ((Nat.le_add_left _ _).trans hExistsSingleMembership)⟩
  have starIdentitySubEqAddNeg := div_ne_zero (mul_ne_zero hAdjoinSimple (g0Impl y₀ v₀)) (pow_ne_zero (w * (existsFderivContDiff D + 1) + 1) s0)
  have comapIffValuation : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • sAImpl z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact evalEqFderiv.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), i1Impl, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => logLeNatAbs _ en _ (aevalMembership w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le hExistsSingleMembership, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le divisorsImageInr)).trans hExistsSingleMembership, b0Impl⟩, ⟨ind, starIdentitySubEqAddNeg⟩, al i,
      fun j => ⟨sz j, valueNeZero_198 ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      prodLeNorm bs totalDegreeIffEval pr analyticAtGtPolynomial cc E singleMembership comapIffValuation (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((primrecGt y m).trans (by rw [← vAddRingChar y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (existsFderivContDiff D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((powBoundInProof_23 _).trans ((congrArg (eval · P) (univPiFinset (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (aevalMembershipDistinct aMembership (rNeEval hDistBound_14) (rNeEval hPowIdentity_165) v₀ s0) starIdentitySubEqAddNeg fun o => (al i o).2⟩
  have b4Impl : 0 ≤ (Q + B₃ + 2) ^ c₄ (existsFderivContDiff D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (existsFderivContDiff D) = B₄ at *
  have pointSubmoduleLePow := mul_nonneg ContainsSpecialLinearPtsCondition b4Impl
  have LatticeSubmoduleCondition : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), PowLePowRightOneLeTwoCondition (Y * B₄) (∏ i ∈ I, d i) := fun I => ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.inlMemInr I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans cardInProof_8) b4Impl)
  have li := fun j => (mvPolynomialLin _ _ _ D.X _ _ 1 1 _ s z one_pos (impExp (cardGtSum_2 (T' j) fun i => (t3Impl j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => impExp (cardGtSum_2 (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have phiInProof : (0 : ℝ) ≤ existsFderivContDiff D + 1 + (existsFderivContDiff D + 1).factorial * ((Y + 2) ^ c₂ (existsFderivContDiff D)) ^ (existsFderivContDiff D + 1) := by positivity
  generalize (existsFderivContDiff D + 1 + (existsFderivContDiff D + 1).factorial * ((Y + 2) ^ c₂ (existsFderivContDiff D)) ^ (existsFderivContDiff D + 1) : ℝ) = pointsValue at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero hZModIdentity_16 (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) hAdjoinSimple,
    ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.mul (ConsInjectiveIffLinearIndependentTheory.mul hDistBound_14 (d3 _)) hPowIdentity_165) (by linarith), by linarith⟩, ⟨singleMembership, aMembership, fun j => dimBound_4 (li j) (by linarith)⟩,
    dimBound_4 (impExp (addGtMul_4 hDistEqBy_18 (ConsInjectiveIffLinearIndependentTheory.mul hDistBound_14 (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, algebraicIndependentNeZero, -⟩ := rtImpl y v _ 1 none (subringGtMul_2 _ subgroupInProof_16)
  have g1 := g0Impl y v
  refine ⟨g1, s1, fun j => valueNeZero_198 algebraicIndependentNeZero (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := AlgebraicNumbersImpl) (inv_mem (rNeEval hDistBound_14))⟩ : subfieldInProof_5 (afImpl (sAImpl z A y))))).mul
      (isIntegralSubfield (onePosSubring (derivationMatrixGt i) v.1 s1))
    have b := ((rtImpl y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hZModIdentity_16])).mp a)).1
    rw [pow_one] at b
    exact algLeCard (one_mul (z y i) ▸ b :) (powIdentity_18 _ (Nat.le_add_left _ _))
  · obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := v₀.subgroupEquiv_2 v
    have hAevalEqAlgebraMap_7 : ∀ j, φ (sAImpl z A y₀ j) = sAImpl z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, mvPolynomialAeval_74 _ (aMembership j k)]; exact congrArg _ (mvPolynomialInProof_1022 (some k)))
    have a := mulBoundInProof_5 (submoduleInProof_343 (d2 i) φ mvPolynomialAeval_74) (ConsInjectiveIffLinearIndependentTheory.mul (ConsInjectiveIffLinearIndependentTheory.mul hPowIdentity_165 (d3 (Finset.univ.erase i))) hPowIdentity_165)
    rw [show φ ∘ aevalMembership w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = afImpl (sAImpl z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (hAevalEqAlgebraMap_7 _) (hAevalEqAlgebraMap_7 _))] at a
    refine logLePow ((congrArg (submoduleInProof_23 q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, hAevalEqAlgebraMap_7, mvPolynomialAeval_74 _ (rNeEval hDistBound_14), mvPolynomialAeval_74 _ (rNeEval hPowIdentity_165), mvPolynomialAeval_74 _ (rNeEval (d1 i)),
      show φ (z y₀ i) = z y i from mvPolynomialInProof_1022 (some i), show φ (lam * _) = lam * pderivDivisibility D β (sAImpl z A) y ^ w from mvPolynomialInProof_1022 none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * pderivDivisibility D β (sAImpl z A) y ^ w = G, sAImpl z A y 0 = t at g1 s1
    field_simp
    ring
end PureShimura.AlgebraicCoordinates.H.B2Impl
