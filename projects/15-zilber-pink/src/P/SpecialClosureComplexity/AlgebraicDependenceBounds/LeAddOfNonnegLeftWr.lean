import P.SpecialClosureComplexity.AlgebraicDependenceBounds.PderivNone

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AlgebraicCoordinates.matrixInProof_25
open Matrix PureShimura.AlgebraicCoordinates.K
open W (PowLePowRightOneLeTwoCondition CardCondition SubringLamCondition_2 existsFderivContDiff pderivDivisibility)

theorem evalIff_9 {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : YUConditionCondition_3 := fun colIdentity pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := ackBound n c₁
  refine ⟨c, fun D r M w z Δ totalDegreeIffEval constantZeroMvPolynomial E r' u β Q S B constantZeroImpl hβ hQ starIdentity_2 valuationEqOne_8 sp hS => ?_⟩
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
