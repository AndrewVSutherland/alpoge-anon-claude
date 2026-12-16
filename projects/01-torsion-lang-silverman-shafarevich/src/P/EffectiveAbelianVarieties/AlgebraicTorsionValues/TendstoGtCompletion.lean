import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckBound2
import P.EffectiveAbelianVarieties.UniformTorsionBounds.Conj
import P.EffectiveAbelianVarieties.UniformTorsionBounds.MkValGt
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.RangeRestrictBij
set_option autoImplicit false

open TorsionPoints in
theorem CanonicalHeights.P.TransFaithfulSMulApplyMemSpanImageTheory.matrixFactorial_2 (leRflSubMembership : MatrixSubgroupCondition) (spanIdentity_17 : ContainsSpecialLinearMinpoly) (continuousLinearMapProj : MatrixContainsSpecialLinearCondition) (num : TorsionPoints.PrimrecPrimrecRelCondition_2) {h R : ℕ} {k : SiegelModularVarieties.MumfordTateBounds.snocLast} {W : SiegelModularVarieties.Pt h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (pMemIdeal : TorsionPoints.Over k W) : ∃ N ≤ TorsionPoints.finrankEqSubmodule 99 R (Module.finrank ℚ k),
      TorsionPoints.Proj (TorsionPoints.Hom (.stabInProof_5 (-SiegelModularVarieties.ofRealIdentity W)) (.stabInProof_5 (-SiegelModularVarieties.ofRealIdentity W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, smImpl⟩ := leRflSubMembership h R k W sc fd pMemIdeal
  obtain ⟨factorialBound, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : adjoinEqA ℝ (1 : SiegelModularVarieties.matrixSymplecticGroup h ℤ) * -SiegelModularVarieties.ofRealIdentity W = -SiegelModularVarieties.ofRealIdentity W * adjoinEqA ℝ (1 : SiegelModularVarieties.matrixSymplecticGroup h ℤ) := by
    rw [TorsionPoints.P.SubalgebraEndMatrixCondition.singleIdentity_12, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (continuousLinearMapProj (SiegelModularVarieties.idealMvPowerSeries_2 h) h R _ _ (-SiegelModularVarieties.ofRealIdentity W) factorialBound hR
    ((continuousLinearMapProj (SiegelModularVarieties.idealMvPowerSeries_2 h) h R 0 W _ factorialBound hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ pMemIdeal.1).1 γ) red.1).2 ⟨red, spanIdentity_17 h R _ _ 𝔥 factorialBound hR adm smImpl⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ factorialBound (by omega) (by omega) (num.1 9 16 17 R _ _ factorialBound (by omega) (by omega) le_rfl)), pr⟩

open CanonicalHeights.P.TransposeMulTraceMulCycleTheory CanonicalHeights.P.TransFaithfulSMulApplyMemSpanImageTheory Matrix Module in
theorem CanonicalHeights.P.tendstoGtCompletion (canonicalHeights_16 : CanonicalHeights.SubringSubmoduleCondition_4) (leRflSubMembership : TorsionPoints.MatrixSubgroupCondition) (spanIdentity_17 : TorsionPoints.ContainsSpecialLinearMinpoly) (continuousLinearMapProj : TorsionPoints.MatrixContainsSpecialLinearCondition) (adj : TorsionPoints.OneTraceCondition) (nm : TorsionPoints.PrimrecPrimrecRelCondition_2) : CanonicalHeights.AddSubmonoidProjCondition := by
  intro h e W c ε θ minpolyIdentity k fd lv U hU
  have s : W ∈ SiegelModularVarieties.pNeEval h := minpolyIdentity.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, TorsionPoints.Proj (TorsionPoints.Hom (.stabInProof_5 (-SiegelModularVarieties.ofRealIdentity W)) (.stabInProof_5 (-SiegelModularVarieties.ofRealIdentity W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := matrixFactorial_2 leRflSubMembership spanIdentity_17 continuousLinearMapProj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (elimBound_3 minpolyIdentity k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (canonicalHeights_16 _ e W c ε θ minpolyIdentity k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (ackBound 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (SiegelModularVarieties.idealMvPowerSeries_2 h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = SiegelModularVarieties.matrixInProof_36 W *ᵥ fun i => (v i : ℂ) :=
    ⟨(SiegelModularVarieties.matrixInProof_36 W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => injectiveInProof_74 s ((ho a).symm.trans (q.trans (ho b)))
  have lieLeNorm := TorsionPoints.P.BinaryPolynomialSourceConditionSub.contDiffAtGtFderiv_2 s
  obtain ⟨y, derivationGtGt, H⟩ := subMemU (TorsionPoints.P.SubalgebraEndMatrixCondition.subgroupIffMul (.stabInProof_5 (-SiegelModularVarieties.ofRealIdentity W))) lieLeNorm.2.1.1 lieLeNorm.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ lieLeNorm).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, CanonicalHeights.P.TransposeMulTraceMulCycleTheory.ofRealIdentity_3, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (TorsionPoints.P.TransposeMulSingleOneDotProductTheory.matrixIdentity_225 s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := ComplexTori.T.RingAutSumUpdateOfMemTheory.addSubgroupIff_2.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (mulVecDotProductGt_4 W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [fderivEqZero, ThetaCharacteristics.K.weierstrassPIdentity]) hU
  have hb := (TorsionPoints.P.SubalgebraEndMatrixCondition.subgroupIffMul _ _).1 derivationGtGt
  obtain ⟨M, hM⟩ := morGtBound (TorsionPoints.P.TransposeMulSingleOneDotProductTheory.matrixIdentity_225 s) (injectiveInProof_74 s) fromRowsEqOne_2 hb
  have pd := ((SiegelModularVarieties.coefficientNormInProof_2 _).1 W s).2.2.1
  have smImpl := cardDistinct s hb hM fun x => (distBound_4 pd (matrixIdentity_466 s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, valGt y, M, pr.1, hN, ⟨M, smImpl⟩, valGtMemSubmodule y, smImpl.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
