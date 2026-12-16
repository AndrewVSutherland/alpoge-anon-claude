import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.TagIdentitySubmodule

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField PairBothTheory
open scoped NNReal

theorem unfoldMean_3 : FinrankConditionCutOutInWeight_6 := by
  intro hA bothInProof_5 argumentInProof_3 naturalInProof_50 iSupConstZero_2
  unfold BothIntegralIdentityCondition ArithmeticPairCondition
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨hje, hBoth_6, connectedComponentInInProof_2, hBoth_3, hBoth_4, hBoth_5⟩ := naturalInProof_50 L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hAevalGtElim_2 : SubmoduleColIdentityCondition (arithmeticPair N σ) := (bothInProof_5 L Ω t hB N).1 σ hT.atTopAlgebraMap
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨hCastMatrixIdentity_2, hHNN_2⟩ := hBoth_5 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => algEquivRestrictNormalCommutesMem hNN' hG σ hc
  have hloc := iSupConstZero_2 L Ω t hB N σ V V' r j ν ν' e hT
  have MvPolynomialDerivationCarrier := hA.degree L Ω t hB (V × V') V V
  have IntermediateFieldValuationSubring := hA.degree L Ω t hB V V' V
  have hDegreeIdentity_7 := hA.degree L Ω t hB V' V V
  have hμ : SubmoduleSpanCondition_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      integralIdentity_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        integralIdentity_2 ν (.span Ω (Set.range e)) + integralIdentity_2 ν' (.span Ω (Set.range (j ∘ e))) :=
    IntermediateFieldValuationSubring.prod ν ν' _ _ hT.spanRange_3 hBoth_6
  have hP : SubmoduleSpanCondition_2 (expLenTagIdentity N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, appendInProof_3 j e, submoduleEqBoth j e,
      tagIdentitySubmodule hNN' hσ hT.heightConjectureIffRoot hT.ind hje hCastMatrixIdentity_2 hHNN_2 fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := IntermediateFieldValuationSubring.basis ν r e hT.spanRange_3 hT.ind
    obtain ⟨-, -, -, h₂⟩ := hDegreeIdentity_7.basis ν' r (j ∘ e) hBoth_6 hje
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) hAevalGtElim_2.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, hMulIdentity_15⟩ := hp b hb
    refine (appendGt_2 hb₁ hb₂).congr fun p hp => ?_
    rw [submoduleEqBoth] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [hMulIdentity_15, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have hdrop : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLenTagIdentity N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * arithmeticPair N σ b := funext fun b => (hloc b).2.2.1
  have hsmImpl : eNNRealLeBall (fun b => (r : ℝ) * arithmeticPair N σ b) = r * eNNRealLeBall (arithmeticPair N σ) :=
    hM.vInProof.smul (r : ℝ) _ hAevalGtElim_2
  have hde := (MvPolynomialDerivationCarrier.drop_eq _ _ _ hμ.1 hP).2
  rw [hdrop] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J hJImpl a ha
  have padicNormInProof_3 := MvPolynomialDerivationCarrier.sub _ _ J hμ.1 hJImpl
  have hDMemJ := MvPolynomialDerivationCarrier.drop_eq _ _ J padicNormInProof_3 (MvPolynomialDerivationCarrier.sub _ _ J hP hJImpl)
  have hfb := finrankEqAdd_7 hT.ind hje
  have hptImpl : ∀ b, ((finrank Ω J : ℝ) - r) * arithmeticPair N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLenTagIdentity N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, submoduleSpanInProof_52, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-arithmeticPair N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : logLeNatAbs c = arithmeticPair N σ b := by simp only [logLeNatAbs, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * expLenTagIdentity N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).hValuePos_19 (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) submoduleSpanInProof_52 hJImpl hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * arithmeticPair N σ b =
        r * arithmeticPair N σ b - ((r : ℝ) + r - finrank Ω J) * arithmeticPair N σ b := by ring
    rw [he1]
    exact hds
  have hscImpl : SubmoduleColIdentityCondition fun b => ((finrank Ω J : ℝ) - r) * arithmeticPair N σ b :=
    SubmoduleColIdentityCondition.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) hAevalGtElim_2 hAevalGtElim_2
  have hmono := hM.vInProof.mono hM.both hscImpl hDMemJ.1 hptImpl
  have hsm2 : eNNRealLeBall (fun b => ((finrank Ω J : ℝ) - r) * arithmeticPair N σ b) =
      ((finrank Ω J : ℝ) - r) * eNNRealLeBall (arithmeticPair N σ) :=
    hM.vInProof.smul _ _ hAevalGtElim_2
  have hCutEqMin := (argumentInProof_3 L Ω t hB (V × V') _ J padicNormInProof_3).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := hJImpl hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have hMemFilterDistinct := (MvPolynomialDerivationCarrier.line _ _ p hμ.1 (hJImpl hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (hBoth_3 _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have hvImpl := hBoth_4 _ hw hw0
      rw [AddEquiv.apply_symm_apply] at hvImpl
      have hl2Impl := (hDegreeIdentity_7.line ν' _ p.2 hBoth_6 hp2 h2).1
      have hm := hM.vInProof.mono hM.both hMemFilterDistinct hl2Impl fun b =>
        negLeNegIffLogLeLogLe (valuePos_123 (hBoth_6.1 b) hp2 h2) le_sup_right
      exact hm.trans (hvImpl.le.trans (ha _ hw hw0))
    · have hl1Impl := (IntermediateFieldValuationSubring.line ν _ p.1 hT.spanRange_3 hp1 h1).1
      have hm := hM.vInProof.mono hM.both hMemFilterDistinct hl1Impl fun b =>
        negLeNegIffLogLeLogLe (valuePos_123 (hT.spanRange_3.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [hDMemJ.2]

end Arithmetic.FunctionFieldCurves.Pair
