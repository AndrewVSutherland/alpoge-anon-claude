import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem starIdentity_75.starIdentity {L : Type} [Field L] {S : FintFieldAlgRedData L} (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) (δ γ : S.endInProof) (h : γ.1 = δ.1)
    (hNeInProof : γ ≠ δ) (h0 : (E δ.1).asIdealEqP = 0) (hp : ∀ ε : S.endInProof, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => hNeInProof (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem submoduleCompletionRangeBound_2 : GroundValConditionCondition_2 := by
  intro submoduleCompletion K grImpl cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := submoduleCompletion.aevalEqAlgebraMap
  have hβ : β ∈ S.rangeBound := (Finset.mem_filter.1 he).1
  obtain ⟨-, isUnitComap, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, f4⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.endInProof, M.mvPolynomialEqEval_2 X n γ.1 q = 1 → (∀ x, M.Over x γ → x.oneLeFinrank 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.topInProof γ).1 (q * M.gen X γ ^ n) = M.mvPolynomialEqEval_2 X n (S.topInProof γ).1 q ∧
      γ.2.valuationIdentity (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.valuationIdentity (M.ratFuncEqTop X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.valuationIdentity (M.ratFuncEqTop X n q γ.1 * S.gen γ ^ n) = (evalLePow L (M.ratFuncEqTop X n q γ.1) + n • ((S.X γ.1).K + S.wittVectorRangeBound γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, wittVector⟩ := grImpl L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, EtaleCoordinates.mvPolynomialEqEval_2] at h
    have tendstoGtAtTop : M.ratFuncEqTop X n q γ.1 ≠ 0 := (hM.toValuationAlgebraMapInjRedData.redIff h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.valuationIdentityIff q0).1 ((coeffIff_2 cl).1 hq x)
    · rw [wittVector h.le, cl.unfoldVAdd _ _ _ _ _ (mul_ne_zero tendstoGtAtTop (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.unfoldVAdd _ _ _ _ _ tendstoGtAtTop (zpow_ne_zero n (sg γ).1), γ.2.valuationIdentityIdentity cl.unfoldVAdd (sg γ).1, (sg γ).2,
        Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 tendstoGtAtTop]
      rfl
  have contDiffAtInProof_2 : ∀ q ∈ X.R n 0, ∀ γ ∉ S.rangeBound, M.mvPolynomialEqEval_2 X n γ.1 q = 1 →
      0 ≤ (evalLePow L (M.ratFuncEqTop X n q γ.1) + n • ((S.X γ.1).K + S.wittVectorRangeBound γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨k1Impl, k2Impl, -, k4, k5⟩ := key q hq γ h
    rw [← k5, ← k4, ← γ.2.valuationIdentityIff ((hM.toValuationAlgebraMapInjRedData.redIff k2Impl.le).1 k2Impl)]
    exact (hM.value γ _ ⟨k1Impl, k2Impl.le, by rw [S.rangeBoundIffTop.1 hγ]; exact k2Impl.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.rangeBound, M.mvPolynomialEqEval_2 X n γ.1 q = 1 →
      logLeNatAbs (M.mvPolynomialEqEval_2 X n (S.topInProof γ).1 q) ≤ γ.2.valuationIdentity (M.ratFuncEqTop X n q γ.1 * S.gen γ ^ n) * M.lengthInProof γ := fun q hq γ hγ h => by
    obtain ⟨k1Impl, k2Impl, k3, k4, -⟩ := key q hq γ h
    rw [← k3, ← k4]
    exact (K.parInProof_4 L Ω F t ht X b S M hM.pre γ hγ _ k1Impl k2Impl).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, EtaleCoordinates.mvPolynomialEqEval_2] at h
  have castIdentity := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.mvPolynomialEqEval_2 X n i q ≠ 0 := fun i => (map_ne_zero _).2 (castIdentity i)
  have main : logLeNatAbs (M.mvPolynomialEqEval_2 X n (S.signIdentity β).1 q) ≤ β.2.valuationIdentity (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) * M.differentialEqAevalAeval β := by
    obtain ⟨c, c0, hc⟩ := hM.cDistinct_4 (S.topInProof β).1 (castIdentity _)
    replace hc : M.mvPolynomialEqEval_2 X n (S.topInProof β).1 (c • q) = 1 := by rwa [EtaleCoordinates.mvPolynomialEqEval_2, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.topMemRangeBound.2 f1
    have g2 := (f4 _ g1).2 (Or.inr rfl)
    have hc' : M.mvPolynomialEqEval_2 X n (S.topInProof (S.signIdentity β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨k1Impl, k2Impl, -, k4, -⟩ := key q hq β h
    obtain ⟨-, l2Impl, -, logLeMul, addBound_3⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.topInProof β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.parInProof L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ l2Impl)
    have s2 := M.valueNonneg_89 cl (fun z => by simp [z] at k2Impl) k1Impl
    rw [EtaleCoordinates.logLeFinrank, s1, if_pos hβ, one_smul, ← e, k4, logLeMul, addBound_3] at s2
    have s3Impl := starIdentity_75.starIdentity (fun i => evalLePow L (M.ratFuncEqTop X n (c • q) i) + n • ((S.X i).K + S.wittVectorRangeBound i)) _ _ g2
      (fun z => f2 (S.injectiveTop z)) (by
        rw [EqnLocallyOpensToBaseData.mLeAdd, cl.arithmeticCondition_2 _ _ (M.ratFuncEqTop X n _ _) ((hM.toValuationAlgebraMapInjRedData.redIff hc.le).1 hc),
          EqnLocallyOpensToBaseData.minpolyLeNatDegree, ← FintFieldAlgRedData.d,
          (hB.2 _ (S.topMemRangeBound.2 hβ)).2 (by rw [S.hTopIdentity]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 e3Impl => by
        simpa only [] using contDiffAtInProof_2 _ hq' ε (fun z => ((f4 ε z).1 e1).elim e2 e3Impl) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.valuationIdentity (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have c3Impl := congrArg logLeNatAbs hc
    rw [S.hTopIdentity, (ln _ f1).2] at c2
    rw [mulIdentity_170 hM, mulBoundInProof_5 (by simpa using c0) (v0 _)] at c2 c3Impl
    rw [EtaleCoordinates.differentialEqAevalAeval]
    linarith [valueEqZero_15]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := contDiffAtInProof_2 q hq _ hP h
    rw [Finsupp.add_apply, valuationIdentityIdentity_4 (f := M.ratFuncEqTop X n q _) cl.ratFunc_4 ((hM.toValuationAlgebraMapInjRedData.redIff h.le).1 h)] at this
    simpa [isUnitComap, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X n i q) (Finset.mem_univ (S.signIdentity β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (iffUnfoldNegLeNegIff ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
