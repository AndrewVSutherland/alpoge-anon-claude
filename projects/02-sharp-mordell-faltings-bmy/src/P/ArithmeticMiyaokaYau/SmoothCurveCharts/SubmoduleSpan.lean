import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ValuationConditionEqFinitePlace
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SubmoduleNeZero

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
namespace submoduleSpanInProof_8
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem matrixEqFinitePlace (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ hValuePos_27 : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, ValuationCondition v M0 s (hValuePos_27 v)) →
    {v : FinitePlace E | v (hValuePos_27 v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, ValuationCondition v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (hValuePos_27 v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk hk0Impl hValuePos_27 filterInProof_54 hToAffineEqSubset
  by_cases hMulEqOne_2 : M ≤ M0
  · have hEqImpl : M0 = M := le_antisymm hle hMulEqOne_2
    subst hEqImpl
    refine ⟨hValuePos_27, filterInProof_54, hToAffineEqSubset, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := mNotMemHeightOneSpectrum M0 M (by rw [hk]; exact hk0Impl) hMulEqOne_2
    set M1Impl := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have hle1 : M0 ≤ M1Impl := le_sup_left
    have hle2 : M1Impl ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := toAddSubgroupEqIdeal P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup M1Impl.toAddSubgroup M.toAddSubgroup
      hle1 hle2
    set k' := M1Impl.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have hValueNonneg_89 : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact hk0Impl hmul.symm
    have hByIdentity_473 : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero hValueNonneg_89) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, ValuationCondition v M1Impl s B ∧ v B.det = v (hValuePos_27 v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases hvImpl : v.maximalIdeal = P
      · have mvPolynomialInProof_37 : v = FinitePlace.mk P := by rw [← hvImpl, FinitePlace.mk_maximalIdeal]
        subst mvPolynomialInProof_37
        obtain ⟨B, hB, hOneBound_30⟩ := valuationConditionEqFinitePlace P s M0 m hm hP (hValuePos_27 _) (filterInProof_54 _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos hvImpl]; exact hOneBound_30
      · refine ⟨hValuePos_27 v, ⟨(filterInProof_54 v).1, ?_⟩, by rw [if_neg hvImpl, mul_one]⟩
        rw [(filterInProof_54 v).2, submoduleIdentity_159 v P hvImpl M0 m hP]
    choose hAevalEqDFunLike hAddBound_15 locInProof_74 using loc
    have hdet0 : ∀ v : FinitePlace E, v (hValuePos_27 v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (filterInProof_54 v).1).ne'
    have hPv : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have hFinrankEqSubmodule : {v : FinitePlace E | v (hAevalEqDFunLike v).det ≠ 1}.Finite := by
      apply (hToAffineEqSubset.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v hvImpl
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply hvImpl
      rw [locInProof_74, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (hPv v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' hByIdentity_473 s M1Impl M hle2 rfl hValueNonneg_89 hAevalEqDFunLike hAddBound_15 hFinrankEqSubmodule
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (hAevalEqDFunLike v).det) = Real.log (v (hValuePos_27 v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [locInProof_74]
      split_ifs
      · rw [Real.log_mul (hdet0 v) hNpos.ne']
      · rw [mul_one, add_zero]
    have hSupportEqBy_28 : (Function.support fun v : FinitePlace E => Real.log (v (hValuePos_27 v).det)).Finite := by
      apply hToAffineEqSubset.subset
      intro v hvImpl
      simp only [Function.mem_support] at hvImpl
      show v (hValuePos_27 v).det ≠ 1
      intro h1
      exact hvImpl (by rw [h1, Real.log_one])
    have hSupportGt : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v hvImpl
      simp only [Function.mem_support] at hvImpl
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact hvImpl (if_neg (fun h => hno (hPv v h)))
    rw [finsum_congr hsplit, finsum_add_distrib hSupportEqBy_28 hSupportGt,
      finsum_eq_single _ (FinitePlace.mk P) (fun v hvImpl => if_neg (fun h => hvImpl (hPv v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul hNpos.ne' (by exact_mod_cast hValueNonneg_89), add_assoc]

end submoduleSpanInProof_8

open NumberField in
theorem submoduleSpanInProof_8 : CardCarrierCondition_2 := by
  intro _ E K _ _ _ _ M n s hfg hli hOneLeSM hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hOneLeSM j)
  have hfin := submoduleSpanInProof_8.submoduleNeZero_2 s M hfg hMs
  have hgood : ∀ v : FinitePlace E, submoduleSpanInProof_8.ValuationCondition v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : submoduleSpanInProof_8.mvPolynomialIffEval (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [submoduleSpanInProof_8.mvPolynomialIffEval, Matrix.one_apply]
    rw [hrows]
    apply le_antisymm
    · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [submoduleSpanInProof_8.algebraMapIdentity_92]; exact submoduleSpanInProof_8.submoduleMembership_6 (submoduleSpanInProof_8.algebraMapMemTailGt v r) hx
  have hToAffineEqSubset : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, hBallIdentity_7, hsum⟩ := submoduleSpanInProof_8.matrixEqFinitePlace _ s N M hle rfl hfin (fun _ => 1) hgood hToAffineEqSubset
  refine ⟨hfin, β, fun v => hβ v, hBallIdentity_7, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end Arithmetic.Parshin.SchemeSetting
