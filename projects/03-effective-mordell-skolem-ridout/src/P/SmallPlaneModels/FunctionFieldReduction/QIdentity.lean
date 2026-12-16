module
public import P.SmallPlaneModels.FunctionFieldReduction.CondSuccCondition

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

open Classical in
theorem MemTranscendentalTranscendentalData.valuationIdentityDistinct_8 {t : L} (ht : R.MemTranscendentalTranscendentalData t) (hg : genusImpl k L = genusImpl cardFactorial FrameCondition)
    {P : valuationSubringInProof k L} {Q : valuationSubringInProof cardFactorial FrameCondition} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.existsPresheafStalk t) ≤ 1) :
    ∃ a ∈ subalgebraInProof_27 k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.existsPresheafStalk a ≠ 0 ∧
      Q.valuationIdentity (R.existsPresheafStalk a) = if R.CondSuccCondition t P Q then 1 else 0 := by
  have htWImpl : t ∈ R.W := ht.mem
  have hRegAtEqSubsetAdjoin : t ∈ subalgebraInProof_27 k t := redBound_3.2 fun _ h => h
  by_cases hvImpl : P.ev t ∈ R.valuationSubringInProof_11
  · obtain ⟨Q', hQ'⟩ := ht.genEqAeval hg hP hvImpl
    have hb0Impl : R.existsPresheafStalk t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := valuationIdentityIdentity_16 ht.transcendental hQ'.hOneBound_15
    obtain ⟨b, hLeDef, complexInProof_10, hRootsIdentity_2, hbSImpl⟩ := hm m₀ le_rfl {Q}
    have hSubalgebraEqSubalgebraIff : b ∈ subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t) := ((subalgebraIff_2 hb0Impl m₀).1 hLeDef).1
    obtain ⟨f, hfreg, hfW, hfb⟩ := ht.bIdentity_11 hg hSubalgebraEqSubalgebraIff
    have hPf : P.1 f ≤ 1 := redBound_3.1 hfreg P hP
    have logHeightLeFinrank : P.ev f ∈ R.valuationSubringInProof_11 := ht.evalMemCard hfreg hfW hP hvImpl
    have hcWImpl : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 logHeightLeFinrank
    have hValuationIdentity_42 : Q'.1 b < 1 := (Q'.valuationIdentityPos complexInProof_10).1 (by rw [hRootsIdentity_2]; exact one_pos)
    have hres : R.existsPresheafStalk (f - algebraMap k L (P.ev f)) = b := by
      rw [subIdentity_44 hfW hcWImpl, algebraMapIdentity_78, ← hQ'.subalgebraInProof_130 f hfreg hfW, hfb,
        (Q'.valuationIff_7 hValuationIdentity_42.le).2 hValuationIdentity_42, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem hfreg (Subalgebra.algebraMap_mem _ _), sub_mem hfW hcWImpl,
      P.specMapIdentity hPf, by rw [hres]; exact complexInProof_10, ?_⟩
    rw [hres]
    by_cases hAddBound_19 : Q = Q'
    · subst hAddBound_19
      rw [ite_eq_left hQ', hRootsIdentity_2]
    · have hn : ¬R.CondSuccCondition t P Q := fun h => hAddBound_19 (ht.qIdentity_20 hg h hQ')
      rw [ite_eq_right hn, hbSImpl Q (Finset.mem_singleton_self _) hAddBound_19, Finsupp.smul_apply,
        iffMaxIdentityMaxEqRightIff.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => hvImpl (e ▸ zero_mem _)
    have hcWImpl : algebraMap k L (P.ev t) ∉ R.W := fun h => hvImpl (ValuationSubring.mem_comap.2 h)
    have hclt : R.valuationValueGroup (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.valuationValueGroup.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => hcWImpl (iffValuationLeOneIff.2 h))
    have hAlgebraMapIdentity_215 : algebraMap k L (P.ev t)⁻¹ ∈ R.W := iffValuationLeOneIff.2 hclt.le
    have hAlgebraMapEqMulMem : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem hAlgebraMapIdentity_215 htWImpl
    have hprodImpl : R.existsPresheafStalk (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [residueIff hAlgebraMapEqMulMem, map_mul]
      exact mul_lt_one_of_lt_of_le hclt (iffValuationLeOneIff.1 htWImpl)
    have hres : R.existsPresheafStalk (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [subIdentity_44 (one_mem _) hAlgebraMapEqMulMem, hprodImpl, huHcardEqOne, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) hRegAtEqSubsetAdjoin),
      sub_mem (one_mem _) hAlgebraMapEqMulMem, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.specMapIdentity hP
    · rw [ite_eq_right fun h => hvImpl h.evalMemCard, hres]
      simp [valuationSubringInProof.valuationIdentity]

theorem IsSmoothIsSaturatedCondition.qIdentity_13 (h : R.IsSmoothIsSaturatedCondition) : ∃ sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition, ∀ Q : valuationSubringInProof cardFactorial FrameCondition, ∃ t : L,
    R.MemTranscendentalTranscendentalData t ∧ Q.1 (R.existsPresheafStalk t) ≤ 1 ∧ ∀ P, R.CondSuccCondition t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.algebraMapInProof_15
  have hg := h.genusIdentity
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, coeffEqZero_4]; exact isAlgebraic_zero)
  have hTranscendentalDistinct_3 : R.existsPresheafStalk x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have hMulIdentity_248 : ∀ P : valuationSubringInProof k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.searchProcedureMvPolynomial h1 h2, mul_inv_cancel₀ hx0]
    exact P.optionEquivLeftEqAeval (by simp)
  have key : ∀ P : valuationSubringInProof k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.valuationSubringInProof_11) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.valuationSubringInProof_11 := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have logHeightLeFinrank : P.ev x ∉ R.valuationSubringInProof_11 := fun h2 => hP ⟨h1, h2⟩
      have hNeInProof : P.ev x ≠ 0 := fun e => logHeightLeFinrank (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => hNeInProof ((P.valuationIff_7 h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (hMulIdentity_248 P h1 hxi)]
      exact (R.valuationSubringInProof_11.mem_or_inv_mem _).resolve_left logHeightLeFinrank
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.valuationIff_7 hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : valuationSubringInProof k L, ∃ Q : valuationSubringInProof cardFactorial FrameCondition, (P.1 x ≤ 1 ∧ P.ev x ∈ R.valuationSubringInProof_11 → R.CondSuccCondition x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.valuationSubringInProof_11) → R.CondSuccCondition x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.valuationSubringInProof_11
    · obtain ⟨Q, hQ⟩ := hx.genEqAeval hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.fderivIdentity.genEqAeval hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp hspImpl using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.existsPresheafStalk x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.qIdentity_20 hg ((hspImpl P).1 ⟨hPQ.le_one, hPQ.evalMemCard⟩) hPQ⟩
  · have hQi : Q.1 (R.existsPresheafStalk x⁻¹) < 1 := by
      rw [eqInvOfMulEqOneRightMulInvCancelEq]
      exact (Q.1.one_lt_val_iff hTranscendentalDistinct_3).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.fderivIdentity, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.valuationSubringInProof_11) := by
      rintro ⟨h1, h2⟩
      have hmul := hMulIdentity_248 P h1 hPQ.le_one
      have h0 : R.cardFactorial_5 (P.ev x⁻¹) = 0 := by
        rw [← hPQ.subalgebraInProof_130 x⁻¹ (redBound_3.2 fun _ h => h) hx.fderivIdentity.mem]
        exact (Q.valuationIff_7 hQi.le).2 hQi
      have e := congrArg R.integerInProof_4
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.evalMemCard⟩ : R.valuationSubringInProof_11) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← integerIdentity, ← integerIdentity] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.evalMemCard⟩ : R.valuationSubringInProof_11) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.fderivIdentity.qIdentity_20 hg ((hspImpl P).2 hn) hPQ

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
