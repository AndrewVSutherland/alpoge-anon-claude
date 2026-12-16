import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem submoduleCompletionFill : GroundValConditionCondition_3 := by
  intro submoduleCompletion K grImpl L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq hvImpl
  have cl := submoduleCompletion.aevalEqAlgebraMap
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.ratFuncEqTop X n q = 0 from funext fun i => by simp [q0, EtaleCoordinates.ratFuncEqTop, hP.toValuationAlgebraMapInjRedData.redEqZero]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 primrecGtUnpair wittVector using fun β => grImpl L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.valuationIdentity (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.valuationIdentityIff q0).1 ((coeffIff_2 cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have subalgebraInProof_4 : ∀ β ∈ S.rangeBound, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.topMemRangeBound.2 hβ))
  have mem : ∀ β ∈ S.rangeBound, q * M.gen X β ^ n ∈ M.idealMvPowerSeries β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [subalgebraInProof_4 β hβ x hx] using low β x hx), a1 β ▸ hvImpl _, a2 β ▸ hvImpl _⟩
  have primrecSucc : ∀ β : S.endInProof, M.ratFuncEqTop X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.valuationIdentity (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.valuationIdentity (M.ratFuncEqTop X n q β.1) + n * ((S.X β.1).K β.2 + S.wittVectorRangeBound β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [wittVector β (hvImpl _), cl.unfoldVAdd _ _ _ _ _ h1 (u0 β), cl.unfoldVAdd _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.valuationIdentityIdentity cl.unfoldVAdd (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have polynomialMvPolynomial_3 : ∀ β ∈ S.rangeBound, β.2.val (M.ratFuncEqTop X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← wittVector β (hvImpl _),
        β.2.mvPolynomialIdentity_17 cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), primrecGtUnpair β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (coeffIff_2 cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨tendstoGtAtTop, e⟩ := primrecSucc ⟨i, P⟩ h0
    suffices 0 ≤ P.valuationIdentity (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.ringHomBound ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.pushEqSMembership, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound
    · rw [M.valueEqZero_441 fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.valuationIdentityIff tendstoGtAtTop).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.toValuationAlgebraMapInjRedData.redIff (a1 ⟨i, P⟩ ▸ hvImpl i)).2 tendstoGtAtTop
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.rangeBoundIffTop.1 hβ, one_smul])
      have e2 := M.overEqRangeBound (evalLePow Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, valuationIdentityIdentity_4 cl.ratFunc_4 a0, one_smul] at e1 e2
      have e3Impl : M.ringHomBound ⟨i, P⟩ (evalLePow Ω a + E) = M.ringHomBound ⟨i, P⟩ (evalLePow Ω a) + M.ringHomBound ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← e3Impl]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.topMemRangeBound.2 hβ
    rw [polynomialMvPolynomial_3 β hβ, polynomialMvPolynomial_3 _ hβ', hM.redEqTop_3 b.2.1 (mem β hβ), ← PlaceImpl.algebraMapIdentity_12 _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (polynomialIdentityEqResidue hM (algebraMapInProof_17 _) (mem _ hβ').2.1).2, (K.parInProof L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
