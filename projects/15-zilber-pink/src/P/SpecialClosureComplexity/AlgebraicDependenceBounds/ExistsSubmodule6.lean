import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsAbsLeAbsSelf
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.LeAddOfNonnegLeftWr
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.PosFintypeCardLeFinrank

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.matrixInProof_25
open Matrix PureShimura.W.ConsInjectiveIffLinearIndependentTheory
open W (PowLePowRightOneLeTwoCondition)
theorem submoduleGtPow_3 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {n : ℕ} (_ : n ≤ submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 30 submoduleInProof_30) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
theorem submoduleGtPow_5 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {n c₁ : ℕ} (_ : n ≤ submoduleInProof_30) (_ : c₁ ≤ submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 30 submoduleInProof_30) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + b3Impl n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [b3Impl, b1Impl]
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
end PureShimura.AlgebraicCoordinates.matrixInProof_25
namespace PureShimura.AlgebraicCoordinates.matrixInProof_25
open Matrix PureShimura.W.ConsInjectiveIffLinearIndependentTheory
open W (PowLePowRightOneLeTwoCondition)
theorem expPos {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {n c₁ : ℕ} (h0 : n ≤ submoduleInProof_30) (h1 : c₁ ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 32 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun _ : True => ackBound n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := PureShimuraBounds.ContainsSpecialLinearCardCondition_7.powBoundInProof_76 factorialBoundIdentity (submoduleGtPow_3 factorialBoundIdentity h0)
  obtain ⟨b, s₂, hb⟩ := PureShimuraBounds.ContainsSpecialLinearCardCondition_7.powBoundInProof_76 factorialBoundIdentity (submoduleGtPow_5 factorialBoundIdentity h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity s₁ s₂, fun Δ B constantZeroImpl => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (zzImpl n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [zzImpl]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ zzImpl n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end PureShimura.AlgebraicCoordinates.matrixInProof_25
namespace PureShimura.AlgebraicCoordinates.matrixInProof_25
open Matrix PureShimura.AlgebraicCoordinates.K
open W (PowLePowRightOneLeTwoCondition CardCondition SubringLamCondition_2 existsFderivContDiff pderivDivisibility)
set_option maxSynthPendingDepth 3 in
theorem existsSubmodule_63 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (colIdentity : ElimMvPolynomialCondition) (pr : InvariantKernel.ClosureRangeCondition) {n : ℕ} (h0 : n ≤ submoduleInProof_30) (li : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.ElimIsHomogeneousCondition => h n) c) :
    ∃ c ≤ PureShimuraBounds.A 32 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.ProConditionRelativeInequalityAt => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := expPos factorialBoundIdentity h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ totalDegreeIffEval constantZeroMvPolynomial E r' u β Q S B constantZeroImpl hβ hQ starIdentity_2 valuationEqOne_8 sp hS => ?_⟩
  clear h2
  obtain ⟨cd, ch⟩ := ex colIdentity hβ
  obtain ⟨-, M0, M3Impl, finsuppStrictBound, wr'⟩ := E.pos
  have en : existsFderivContDiff D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans totalDegreeIffEval
  have submoduleInProof_37 := fun J => (pr D M w r z β J M0 M3Impl E.isHomogeneousIdentity hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ existsFderivContDiff D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left totalDegreeIffEval 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have hZImpl : (existsFderivContDiff D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (existsFderivContDiff D + 1) ^ existsFderivContDiff D * 1) ≤ zzImpl n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : existsFderivContDiff D + 1 ≤ zzImpl n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans hZImpl
  have derivationInProof_3 : Δ + 1 ≤ zzImpl n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans hZImpl
  obtain ⟨V, SubringMatrixCondition_6, hExpEqLeTrans, hV⟩ := nu Δ B constantZeroImpl
  obtain ⟨V₀, hLeRfl_8, hLeRfl_5, locInl⟩ := nu Δ 0 le_rfl
  generalize zzImpl n Δ = Z at hZImpl eZ derivationInProof_3 SubringMatrixCondition_6 hLeRfl_8
  have hasStrictFDerivAtInProof : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have b0Impl : ∀ V : ℝ, 0 ≤ V → 0 ≤ b3Impl n V := fun V h => by unfold b3Impl b1Impl; positivity
  have hAddEqLeTrans_3 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := b0Impl V₀ hLeRfl_5
    rw [add_zero] at locInl
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans locInl))) hQ
  have mZ : w * (existsFderivContDiff D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (existsFderivContDiff D + 1) + 1 := Nat.succ_pos _
  have hSetoidIdentity := Nat.mul_le_mul hasStrictFDerivAtInProof mZ
  have subringInProof_80 : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul hasStrictFDerivAtInProof ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.imm β hβ _ (AutomorphicForms.P.mvPolynomialEqSum (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, continuousLinearMapInProof⟩ := evalIffAeval ch E starIdentity_2 (fun y m => ⟨t0 y m, fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (ht y m i) hExpEqLeTrans⟩) hΔ hZImpl (by omega) SubringMatrixCondition_6 en hI
    rZ eZ fun J => (submoduleInProof_37 J).1.1
  have detBound := Nat.mul_le_mul hasStrictFDerivAtInProof (Nat.mul_le_mul hasStrictFDerivAtInProof d1)
  have primeInProof : ∀ i, D.subringInProof_4 M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have zilberPinkConjectureEqToL := E.dim M _ _ _ M0 primeInProof valuationEqOne_8
  have valueEqZero_27 := constantZeroImpl.trans hExpEqLeTrans
  have comapIffValuation : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans SubringMatrixCondition_6
  have Vleft : 1 ≤ V := Nat.cast_one.symm.trans_le (comapIffValuation (by omega))
  have rangeIff_2 : ((w * (existsFderivContDiff D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have kV : ((w * (w * (existsFderivContDiff D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 hSetoidIdentity).trans (by push_cast; gcongr)
  have hValuationBoundIdentity : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 zilberPinkConjectureEqToL).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (comapIffValuation (by omega)) ((pow_le_pow_left₀ (by positivity) (comapIffValuation (by omega)) _).trans (pow_le_pow_right₀ Vleft
      (Nat.pow_le_pow_left totalDegreeIffEval 2))) (by positivity) valueEqZero_27) ((pow_le_pow_left₀ (by positivity) (add_le_add kV le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * b1Impl (n + 2) V + V)) := by unfold b1Impl; positivity
  have p2 : B ≤ (V * V + 1) * V := hExpEqLeTrans.trans (le_mul_of_one_le_left valueEqZero_27 (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (existsFderivContDiff D + 1) + 1) + w * k' ≤ Q → (∀ j, SubringMonoCondition M w k' S t (g · j) (b3Impl n V) ∧ D.subringInProof_4 M (w * (w * (existsFderivContDiff D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, PowLePowRightOneLeTwoCondition B (s * u y i)) → ∀ j, PowLePowRightOneLeTwoCondition ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 a4Impl ⟨y, hy, i, ackBound_2⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, analyticAtInProof, l1, l2Impl⟩ := li D r M w z Δ totalDegreeIffEval constantZeroMvPolynomial E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (b0Impl V valueEqZero_27)
      ⟨starIdentity_2.1, fun k l => starIdentity_2.2 k (l.trans a2)⟩ primeInProof valuationEqOne_8 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, b1Impl, b2Impl⟩ := a4Impl y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact evalIff_9 (i := i) b1Impl fun l => b2Impl _) ⟨y, hy, fun o => ackBound_2 ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.ConsInjectiveIffLinearIndependentTheory.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, analyticAtInProof, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [l2Impl y (starIdentity_2.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := b0Impl V valueEqZero_27
    have := comapIffValuation (a := Δ) (by omega)
    exact W.ConsInjectiveIffLinearIndependentTheory.mono (inlIdentity_2 (l1 j) (u := s • u y) hs) (le_trans (add_le_add hValuationBoundIdentity (add_le_add (by gcongr) hExpEqLeTrans))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have instMaxInProof_2 : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, hJImpl⟩ := E.imm β hβ y hy
    hJImpl (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have subringInProof_8 : ∀ i, D.subringInProof_4 M (w * (w * (existsFderivContDiff D + 1) + 1)) fun y => z y i ^ (w * (existsFderivContDiff D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact subringGtPow (E.isHomogeneousIdentity i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (existsFderivContDiff D + 1) + 1)) (fun y i => z y i ^ (w * (existsFderivContDiff D + 1) + 1)) (w * (existsFderivContDiff D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (comapIffValuation rZ).trans (le_self_pow₀ Vleft n.succ_ne_zero)) (by omega) (fun i => ⟨⟨subringInProof_8 i, fun y m => by
      rw [← mul_pow]
      exact W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.pow (ht y m i) _) ((mul_le_mul rangeIff_2 hExpEqLeTrans constantZeroImpl (by positivity)).trans (le_add_of_nonneg_left p1))⟩, subringInProof_8 i⟩)
    (fun y hy => (instMaxInProof_2 y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (instMaxInProof_2 x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (existsFderivContDiff D + 1) → Fin r) (fun y J => pderivDivisibility D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (comapIffValuation rZ) _).trans (pow_le_pow_right₀ Vleft (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (comapIffValuation hasStrictFDerivAtInProof) (by unfold b1Impl; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), subringGtPow (submoduleInProof_37 J) w⟩)
    (fun y hy => (E.imm β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, continuousLinearMapInProof J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, starIdentity_2, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => pNeNatDegree m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J
end PureShimura.AlgebraicCoordinates.matrixInProof_25
namespace PureShimura.AlgebraicCoordinates
open Matrix MvPolynomial
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition ValuationSubringOverCondition_4 MvPolynomialAevalCondition_7 AlgebraicIndependentUnivCondition_2 MvPolynomialIdealCondition_4 AlgebraicIndependentUnivCondition
theorem powGt_105 (leAddOfNonnegLeft : ElimMvPolynomialCondition) (n₀ : ℕ) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.ElimIsHomogeneousCondition => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ hDn hMBound_16 hE k r' n u h g k' S B hB0 hS hu hli hg hMulEqOne_3 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : existsFderivContDiff D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (leAddOfNonnegLeft D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ existsFderivContDiff D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have constantHImpl : ∀ j, D.subringInProof_4 M k' (g · j) := fun j => (hg j).1
  choose aaImpl haaImpl using fun j => (hg j).2
  let H : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ := fun y j => aaImpl j ⬝ᵥ u y
  have hunitInProof_7 : ∀ j, D.subringInProof_4 M k (H · j) := fun j => subringGt_19 hu (aaImpl j)
  have logDiscr_6 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => haaImpl j y hy
  have hAlgebraMapDistinct : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => logDiscr_6 y hy ▸ (hMulEqOne_3 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (hMulEqOne_3 y hy).2
    exact ⟨t, fun i => by rw [ht, logDiscr_6 y hy]; rfl⟩
  have hsuImpl : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, PowLePowRightOneLeTwoCondition B (t * u y l) := fun y => (hH y y.2).1.2
  have eqnCutSubIff : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, PowLePowRightOneLeTwoCondition B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (ConsInjectiveIffLinearIndependentTheory.aevalIff : PowLePowRightOneLeTwoCondition B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose injectiveIdentity hInjectiveIdentityEqISupNonneg hsuImpl using hsuImpl
  choose tg starRingEndInProof_10 eqnCutSubIff using eqnCutSubIff
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (injectiveIdentity p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (injectiveIdentity p.1 * u p.1 q.2)
  have toExtInProof_20 : ∀ p q, PowLePowRightOneLeTwoCondition (B + B) (R p q) := by
    intro p q
    show PowLePowRightOneLeTwoCondition (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (injectiveIdentity p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (injectiveIdentity p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact ConsInjectiveIffLinearIndependentTheory.aevalIff
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact ConsInjectiveIffLinearIndependentTheory.mul (eqnCutSubIff _ _) (hsuImpl _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using ConsInjectiveIffLinearIndependentTheory.mulEqSubmonoid (ConsInjectiveIffLinearIndependentTheory.mul (eqnCutSubIff p.1 p.2.2) (hsuImpl p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact ConsInjectiveIffLinearIndependentTheory.aevalIff
  let V : ((Fin n × Fin r') → ℂ) → MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have hStarRingEnd_5 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * injectiveIdentity p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => aaImpl q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [hStarRingEnd_5]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * injectiveIdentity p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have hspanImpl := ConsInjectiveIffLinearIndependentTheory.hzkImpl (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) toExtInProof_20 hrank x₀ hx₀
  obtain ⟨v, ⟨aevalPderiv_4, hValuationEqOne_3⟩, y₂, hy₂, j₂, hvne⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, PowLePowRightOneLeTwoCondition (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v hvImpl => show v ∈ Z from hc v hvImpl) hspanImpl
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact hAlgebraMapDistinct y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have hSeq : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := aevalPderiv_4 (⟨y, hy⟩, i, j)
      rw [hStarRingEnd_5] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (starRingEndInProof_10 ⟨y, hy⟩ hg0) (hInjectiveIdentityEqISupNonneg ⟨y, hy⟩))
      · exact h4
  have coreInProof_97 : ∀ j, D.subringInProof_4 M k (V v · j) := fun j => subringGt_19 hu (fun l => v (j, l))
  have hXEqCore : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.subringInProof_4 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      subringGtSub_3 (subringGtMul_3 (constantHImpl i) (coreInProof_97 j)) (subringGtMul_3 (constantHImpl j) (coreInProof_97 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => hSeq y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : MatrixMvPolynomialCondition D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have mulRightInProof : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have ht0Impl : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := hXEqCore y hy i j
      rw [ht i, ht j] at h5
      have h6Impl : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 h6Impl).resolve_left ht0Impl
    have hmgImpl : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [mulRightInProof y hy hgy]; ring
    have hCastRingHomNeMapZero : D.OpensDifferentiableAtToMulData (fun y => 1 + m y) := addGt_57 D (differentiableOnConstGt_2 D 1)
      (subGt_21 D (mulGt_63 D (hunitInProof_7 i).1.1 (coreInProof_97 j).1.1) (mulGt_63 D (hunitInProof_7 j).1.1 (coreInProof_97 i).1.1))
    rcases hE.addBoundCanonicalHeights k' (g · l₁) (g · l₁) (fun y => 1 + m y) (constantHImpl l₁) (constantHImpl l₁) hCastRingHomNeMapZero hmgImpl with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have e3Impl : m y₁ = 0 := mulRightInProof y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + e3Impl
  obtain ⟨ψ, hψ, hLamMembership_2⟩ := mulIdentity_851 D H (V v) (fun j => (hunitInProof_7 j).1.1) (fun j => (coreInProof_97 j).1.1) hAlgebraMapDistinct
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => hvne (by rw [hLamMembership_2 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.addBoundCanonicalHeights k (V v · j₂) (H · j₂) ψ (coreInProof_97 j₂) (hunitInProof_7 j₂) hψ (fun y hy => hLamMembership_2 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply hvne
      rw [hLamMembership_2 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact ConsInjectiveIffLinearIndependentTheory.mono (hValuationEqOne_3 (j, l)) (addLePow_87 n₀ D.n (existsFderivContDiff D) Δ M k n r' B hB0 hDn (hde.trans hDn) hMBound_16 hr')
    · intro y hy j
      rw [haaImpl j y hy, ← hc y hy]
      exact (hLamMembership_2 y hy j).symm
theorem existsSubmodule_21 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (b : ElimMvPolynomialCondition) {n : ℕ} (_ : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.ElimIsHomogeneousCondition => h n) c := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, powGt_105 b n⟩
theorem existsSubmodule_32 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (b : ElimMvPolynomialCondition) (p : InvariantKernel.ClosureRangeCondition) {n : ℕ} (h : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 37 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.ProConditionRelativeInequalityAt => h n) c :=
  PureShimuraBounds.ContainsSpecialLinearCardCondition_7.filterInProof_4 (j := 32) (k := 5) (PureShimura.AlgebraicCoordinates.matrixInProof_25.existsSubmodule_63 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) b p (PureShimuraBounds.ValInvImpTheory.powIdentity_2 h) (existsSubmodule_21 factorialBoundIdentity b h))
end PureShimura.AlgebraicCoordinates
