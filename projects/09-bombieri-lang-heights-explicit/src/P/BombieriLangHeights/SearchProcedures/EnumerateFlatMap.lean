import P.BombieriLangHeights.SearchProcedures.NodupIffInjectiveGetInjective

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm ArithmeticSearchHeightsCondition_3 BirationalLiftConditionCondition

theorem enumerateFlatMap : BirationalLiftConditionCondition := by
  intro hC hB carrierInProof_16 hE
  obtain ⟨E, hEcImpl, submoduleSpanInProof_53⟩ := carrierInProof_16.enumerate
  obtain ⟨t, htc, htsImpl⟩ := hE.flatMapInProof (β := SearchProcedure)
  have hn : Computable fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 * q.2 + q.1.2 + 1 :=
    ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.pow (Computable.const 2) Computable.snd) Computable.snd)
      (Computable.snd.comp Computable.fst)) (Computable.const 1)
  refine ⟨fun q => t (E (2 ^ q.2 * q.2 + q.1.2 + 1), q.1.1),
    htc.comp ((hEcImpl.comp hn).pair (Computable.fst.comp Computable.fst)), ?_⟩
  intro s N T x hT hD
  by_cases hnd : T.Nodup
  swap
  · exact Or.inl (nodupIffInjectiveGetInjective s x hnd)
  have hF : ∀ i, i < N → ∃ F : MvPolynomial (Fin (T.length + 1)) ℤ, F ≠ 0 ∧ Bounded s F ∧
      aeval ((fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length) F = 0 := by
    intro i hi
    obtain ⟨F, h0, hb, hz⟩ := hD (i :: T) rfl fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      exacts [hi, hT j hj]
    exact ⟨F, h0, hb, by rw [← belowEqIsLeft]; exact hz⟩
  choose! F hF0 modelInProof_49 hFMemDep using hF
  have hPb : ∀ i < N, NatDegreeBoundedDegreeCondition s (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))) :=
    fun i hi => optionEquivLeftInProof_3 hB (boundedDegreeRename hB (modelInProof_49 i hi) _)
  have hP0 : ∀ i < N, optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i)) ≠ 0 := by
    intro i hi h
    apply hF0 i hi
    have h1 := (optionEquivLeft ℤ (Fin T.length)).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  have oneLeExpExp : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom).eval (x i) = 0 := fun i hi => by
    rw [← aevalEqPolynomial_6, aeval_rename]
    exact hFMemDep i hi
  by_cases hallImpl : ∀ i < N, aeval (fun l => x (T.get l))
      (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).leadingCoeff ≠ 0
  swap
  · simp only [not_forall, not_not, exists_prop] at hallImpl
    obtain ⟨i, hi, hz⟩ := hallImpl
    exact Or.inl ⟨_, Polynomial.leadingCoeff_ne_zero.2 (hP0 i hi),
      boundedDegree hB ((Nat.le_add_left s (s * s)).trans (Nat.le_succ _)) ((hPb i hi).2 _), hz⟩
  refine Or.inr ⟨hnd, ?_⟩
  have hp0 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom) ≠ 0 := fun i hi h => hallImpl i hi (by
    have h1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval fun l => x (T.get l)).toRingHom (hallImpl i hi)
    rw [h, Polynomial.leadingCoeff_zero] at h1
    exact h1.symm)
  have hcode : ∀ i, i < N → ∃ c ∈ E (2 ^ s * s + T.length + 1), CharZeroValuationSubringCondition_2 c (x i) (comapEqValuation T x) := by
    intro i hi
    obtain ⟨k, hk, hk0Impl, hk1Impl⟩ := natDegreeEqPolynomial_7 (hp0 i hi) (oneLeExpExp i hi)
    have mulIdentity_8 : k ≤ s := by
      have := (Polynomial.natDegree_map_le (f := (aeval fun l => x (T.get l)).toRingHom)).trans (hPb i hi).1
      omega
    have hH : Bounded (2 ^ s * s + T.length + 1) (rename (_root_.finSuccEquiv T.length).symm
        ((pderiv none)^[k] (rename (_root_.finSuccEquiv T.length) (F i)))) :=
      boundedDegree hB ((Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) mulIdentity_8)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
        (boundedDegreeRename hB (pderivLeSupportCoeff hB none k (boundedDegreeRename hB (modelInProof_49 i hi) _)) _)
    obtain ⟨c, hMulLeJ, hcvImpl⟩ := submoduleSpanInProof_53 _ (T.length + 1) (Nat.add_le_add_right (Nat.le_add_left _ _) 1) _ hH
    have h0 : ∀ H : MvPolynomial (Fin (T.length + 1)) ℤ,
        pderiv 0 (rename Fin.val H) = rename Fin.val (pderiv 0 H) := fun H => by
      simpa using pderiv_rename Fin.val_injective (0 : Fin (T.length + 1)) H
    have h0Impl : ∀ D : MvPolynomial (Option (Fin T.length)) ℤ,
        pderiv 0 (rename (_root_.finSuccEquiv T.length).symm D) =
          rename (_root_.finSuccEquiv T.length).symm (pderiv none D) := fun D => by
      simpa using pderiv_rename (_root_.finSuccEquiv T.length).symm.injective none D
    refine ⟨c, hMulLeJ, ?_, ?_⟩
    · rw [aevalMvPolynomial hC, hcvImpl, aeval_rename, aeval_rename, rootEqElim, aevalEqPolynomial_6,
        optionEquivLeftEqPolynomial_4, ← Polynomial.iterate_derivative_map]
      exact hk0Impl
    · rw [aevalMvPolynomial hC, searchProcedureMvPolynomial_4 hC, hcvImpl, h0, aeval_rename, h0Impl, aeval_rename, rootEqElim, aevalEqPolynomial_6,
        ← Function.iterate_succ_apply' (pderiv none), optionEquivLeftEqPolynomial_4,
        ← Polynomial.iterate_derivative_map]
      exact hk1Impl
  choose! cd hcode_2 hcd using hcode
  refine ⟨List.ofFn fun j : Fin N => cd j, (htsImpl _ _ _).2 ⟨List.length_ofFn, fun b hb => ?_⟩,
    fun i hi => Or.inr ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact hcode_2 j j.isLt
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact hcd i hi

end Arithmetic.SearchHeights
