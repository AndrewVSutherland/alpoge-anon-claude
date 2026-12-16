import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjQuotient
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open MvPolynomial V.SchemeSetting SearchHeights Encodable MapListSumKerLiftMkTheory
open scoped Classical

theorem inlNotForall : TopConditionCondition_5 := by
  intro T leRflLtPowSelf IsRegularDetCondition IsDomainHenselianLocalRingCondition PB PrimeMatrixCondition IntermediateFieldLeAntisymmIffClass E r m x hP hL
  rcases PB r m x hL with hpos | hUnivGtGood
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [ArithmeticCondition_49, not_forall, not_le] at hUnivGtGood
  obtain ⟨L, Ω, iL, letIResidueField_2, iA, τ, hB, x', hS, hlt⟩ := hUnivGtGood
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hSLeStep : ∀ j, aevalEqRange r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : IntermediateFieldSubmoduleRangeData r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (hSLeStep (2 * i)).2 h
      simpa [aevalEqRange, show 2 * i < 2 * r by omega] using this
    · have := (hSLeStep (2 * j + 1)).2 h
      simpa [aevalEqRange, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := PrimeMatrixCondition L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := leRflLtPowSelf.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := existsMvPolynomialAeval_4 _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have rEqZero : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : srcInProof r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← srcIff IsDomainHenselianLocalRingCondition φ, ha, hg, ht, rEqZero]
    exact hneg
  have argumentInProof_41 : MonicConditionCondition r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (srcIff IsDomainHenselianLocalRingCondition ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← rEqZero, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : ReadCondition (aevalEqRange r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, polynomialIdentity_14, polynomialIdentity_14, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨IsAlgebraicSubringCondition_2, -, numInProof_6⟩ := IntermediateFieldLeAntisymmIffClass.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : ArithmeticSearchHeightsCondition (IsAlgebraicSubringCondition_2 (E, r)) (aevalEqRange r x) := (numInProof_6 (E, r) _).1 ((effectiveFormIff E r x).2 hP)
    exact (numInProof_6 (E, r) _).2 (leRflLtPowSelf.shadow _ _ _ hS'' h1)
  have hInlEqBy_2 : IntermediateFieldSubmoduleRangeData r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, primesInProof_23⟩ := IntermediateFieldLeAntisymmIffClass.neg
  obtain ⟨W, -, hW⟩ := IsRegularDetCondition
  obtain ⟨p, hpW, ⟨t0, ht0Impl⟩, hcaseImpl⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have hinImpl : ArithmeticSearchHeightsCondition (EN (E, r, n, N)) (logGtRec (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (primesInProof_23 (E, r, n, N) _).1 ⟨_, hP'', hInlEqBy_2, argumentInProof_41⟩
  have hNeInProof : p.val (logGtRec (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (logGtRec (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [unfoldSearchProcedureGt, arithmeticEffectiveFormEq]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (logGtRec Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (logGtRec Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (logGtRec (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [unfoldSearchProcedureGt, unfoldSearchProcedureGt, arithmeticEffectiveFormEq, arithmeticEffectiveFormEq, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have e3Impl : p.val (logGtRec Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have e4 : p.val (logGtRec Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (logGtRec Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (logGtRec Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [unfoldSearchProcedureGt, unfoldSearchProcedureGt, arithmeticEffectiveFormEq, arithmeticEffectiveFormEq]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [e3Impl, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply ht0Impl
    have e5 : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (logGtRec Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (logGtRec t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [unfoldSearchProcedureGt, arithmeticEffectiveFormEq]
      congr 2
      · simp
      · funext i
        simp
    rw [← e5, e4, map_zero]
  rcases hcaseImpl with hA | hB'
  · exact absurd (hA _ hinImpl) hNeInProof
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, ht0Impl⟩, fun s hs => ?_⟩⟩
  have hsh : ArithmeticSearchHeightsCondition (EN (E, r, n, N)) (logGtRec s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨powBoundInProof_2, h1, h2, h3⟩ := (primesInProof_23 (E, r, n, N) _).2 hsh
  exact ⟨powBoundInProof_2, h1, h2, effectiveForm_18 IsDomainHenselianLocalRingCondition (le_max_left _ _) h3⟩

end Arithmetic.EffectiveFormImpl
