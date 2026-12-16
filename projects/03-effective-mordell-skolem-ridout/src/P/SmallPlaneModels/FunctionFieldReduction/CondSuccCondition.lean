module
public import P.SmallPlaneModels.FunctionFieldReduction.BIdentity

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

omit [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] in
variable (R) in
structure CondSuccCondition (t : L) (P : valuationSubringInProof k L) (Q : valuationSubringInProof cardFactorial FrameCondition) : Prop where
  le_one : P.1 t ≤ 1
  evalMemCard : P.ev t ∈ R.valuationSubringInProof_11
  hOneBound_15 : Q.1 (R.existsPresheafStalk t) ≤ 1
  subalgebraInProof_130 : ∀ f ∈ subalgebraInProof_27 k t, f ∈ R.W → Q.ev (R.existsPresheafStalk f) = R.cardFactorial_5 (P.ev f)

variable {t : L}

theorem MemTranscendentalTranscendentalData.genEqAeval (ht : R.MemTranscendentalTranscendentalData t) (hg : genusImpl k L = genusImpl cardFactorial FrameCondition) {P : valuationSubringInProof k L}
    (hP : P.1 t ≤ 1) (hvImpl : P.ev t ∈ R.valuationSubringInProof_11) : ∃ Q, R.CondSuccCondition t P Q := by
  have htA : R.existsPresheafStalk t ∈ subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t) := redBound_3.2 fun _ h => h
  have logHeightLeFinrank : ∀ f ∈ subalgebraInProof_27 k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ subalgebraInProof_27 k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.existsPresheafStalk (f - algebraMap k L (P.ev f)) = R.existsPresheafStalk f - algebraMap cardFactorial FrameCondition (R.cardFactorial_5 (P.ev f)) ∧
      R.valuationValueGroup (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf hfW
    have he := ht.evalMemCard hf hfW hP hvImpl
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem hfW he, by
      rw [subIdentity_44 hfW he, algebraMapIdentity_78], ?_⟩
    rw [P.optionEquivLeftEqAeval (a := 0) (by simpa using P.specMapIdentity (hf P hP))]
    simp
  let I : Ideal (subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t)) :=
    { carrier := {b | ∃ f ∈ subalgebraInProof_27 k t, f ∈ R.W ∧ R.existsPresheafStalk f = b ∧
        R.valuationValueGroup (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, hfW, hfaImpl, hfv⟩ ⟨g, hg', hgW, hgb, hgvImpl⟩
        refine ⟨f + g, add_mem hf hg', add_mem hfW hgW, by
          rw [huHcardIdentity hfW hgW, hfaImpl, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.addIdentity_16 (hf P hP) (hg' P hP), map_add]
        exact R.valuationValueGroup.map_add_lt hfv hgvImpl
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.optionEquivLeftEqAeval (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, hfW, hfb, hfv⟩
        obtain ⟨g, hg', hgW, hgcImpl⟩ := ht.bIdentity_11 hg c.2
        have hgeImpl := ht.evalMemCard hg' hgW hP hvImpl
        refine ⟨g * f, mul_mem hg' hf, mul_mem hgW hfW, by
          rw [huHcardIdentity_2 hgW hfW, hgcImpl, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.searchProcedureMvPolynomial (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (iffValuationLeOneIff.1 hgeImpl)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.existsPresheafStalk t - algebraMap cardFactorial FrameCondition (R.cardFactorial_5 (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := logHeightLeFinrank t (redBound_3.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.existsPresheafStalk t = algebraMap cardFactorial FrameCondition (R.cardFactorial_5 (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, hfW, hf1, hfv⟩ => ?_
    have hgW : f - 1 ∈ R.W := sub_mem hfW (one_mem _)
    have hgvImpl : R.valuationValueGroup (f - 1) < 1 := by
      rw [← residueIff hgW, subIdentity_44 hfW (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.optionEquivLeftEqAeval (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.algebraMapEqOne_3 h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hcWImpl : c • (f - 1) ∈ R.W := iffValuationLeOneIff.2 hc.le
    have hCNotMemAdjoin : c • (f - 1) ∈ subalgebraInProof_27 k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.evalMemCard hCNotMemAdjoin hcWImpl hP hvImpl
    have hAlgebraMapEqSub : R.valuationValueGroup (algebraMap k L c⁻¹) = R.valuationValueGroup (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.addIdentity_16 (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (hCNotMemAdjoin P hP))),
      P.searchProcedureMvPolynomial hPc (hCNotMemAdjoin P hP), P.optionEquivLeftEqAeval (f := (1 : L)) (a := 1) (by simp),
      P.optionEquivLeftEqAeval (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.valuationValueGroup.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, hAlgebraMapEqSub]
    exact (mul_le_of_le_one_right' (iffValuationLeOneIff.1 hce)).trans_lt hgvImpl
  obtain ⟨Q, hOneLeMul_3, hMvPolynomialIdentity_15⟩ := oneStrictBound_15 (subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t)) I h0 h1
  refine ⟨Q, hP, hvImpl, hOneLeMul_3 _ htA, fun f hf hfW => Q.optionEquivLeftEqAeval ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := logHeightLeFinrank f hf hfW
  exact hMvPolynomialIdentity_15 ⟨_, sub_mem (ht.subalgebraMembership_5 hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem MemTranscendentalTranscendentalData.qIdentity_20 (ht : R.MemTranscendentalTranscendentalData t) (hg : genusImpl k L = genusImpl cardFactorial FrameCondition) {P : valuationSubringInProof k L}
    {Q Q' : valuationSubringInProof cardFactorial FrameCondition} (h : R.CondSuccCondition t P Q) (h' : R.CondSuccCondition t P Q') : Q = Q' := by
  by_contra hNeInProof
  obtain ⟨m₀, hm⟩ := valuationIdentityIdentity_16 ht.transcendental h.hOneBound_15
  obtain ⟨b, hb, b0Impl, hBMemRoots, hRootsIdentity_2⟩ := hm m₀ le_rfl {Q'}
  have hValuationIdentityIdentity_44 : Q'.valuationIdentity b = 0 := by
    rw [hRootsIdentity_2 Q' (Finset.mem_singleton_self _) (Ne.symm hNeInProof), Finsupp.smul_apply,
      iffMaxIdentityMaxEqRightIff.2 h'.hOneBound_15, smul_zero, neg_zero]
  have hMem_21 : b ∈ subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t) := fun Q'' hAevalDistinct_6 => (hb Q'').trans (by
    rw [Finsupp.smul_apply, iffMaxIdentityMaxEqRightIff.2 hAevalDistinct_6, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, hfW, rfl⟩ := ht.bIdentity_11 hg hMem_21
  have hAevalGtElim : Q.ev (R.existsPresheafStalk f) = 0 :=
    (Q.valuationIff_7 ((Q.vAddIffValuation _).1 (by omega))).2 ((Q.valuationIdentityPos b0Impl).1 (by omega))
  have hPolynomialIdentity_5 : Q'.ev (R.existsPresheafStalk f) ≠ 0 := fun e =>
    absurd ((Q'.valuationIdentityPos b0Impl).2 ((Q'.valuationIff_7 ((Q'.vAddIffValuation _).1 hValuationIdentityIdentity_44.ge)).1 e)) (by omega)
  exact hPolynomialIdentity_5 ((h'.subalgebraInProof_130 f hf hfW).trans ((h.subalgebraInProof_130 f hf hfW).symm.trans hAevalGtElim))

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
