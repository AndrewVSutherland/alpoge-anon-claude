module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

theorem arithmeticRoth_98 (hN : NumberFieldFormHeightCondition_6) (hP : NumberFieldFinitePlaceCondition_35) (hU : ComputableConditionCondition_5)
    (hB : ArithmeticRothCondition_46) (hV : DisjointCondition) (hC : CommGroupCondition)
    (hA : DisjointConditionCondition_2) : ComputableConditionCondition_7 :=
  fun valueInProof_6 => hA hV (hB hP (hU valueInProof_6 hN)) hC

theorem arithmeticRoth_86 (A : ℕ → ℕ → ℕ) (hV : DisjointCondition)
    (hU : ComputableConditionCondition_4 A) (hA : DisjointConditionCondition A) : ComputableConditionCondition_6 A :=
  fun valueInProof_6 => hA hV (hU valueInProof_6)

theorem arithmeticRoth_94 (A : ℕ → ℕ) (hMC : FactorialCondition_12) (hCF : FactorialCondition_9)
    (hLogBound_47 : FactorialConditionCondition_8) (hPowBound_76 : FactorialCondition_11) (hV : DisjointCondition)
    (algebraMapInProof_155 : ComputableConditionCondition_3 A) (hIcoMembership_2 : ArithmeticRothCondition_39) (hAlgebraMapMembership : FactorialConditionDisjointCondition A)
    (hAs : PrimeConditionCondition_18 A) : ComputableConditionPrimeCondition A :=
  fun hZImpl => hAs (hAlgebraMapMembership (hLogBound_47 hMC hCF) hPowBound_76 hV (algebraMapInProof_155 hZImpl) hIcoMembership_2) (hLogBound_47 hMC hCF)

theorem factorialArithmeticRoth_2 (hMC : FactorialCondition_12) (hCF : FactorialCondition_9)
    (hLogBound_47 : FactorialConditionCondition_8) (hPowBound_76 : FactorialCondition_11) (hV : DisjointCondition)
    (algebraMapInProof_155 : ∀ A, ComputableConditionCondition_3 A) (hIcoMembership_2 : ArithmeticRothCondition_39) (hAlgebraMapMembership : ∀ A, FactorialConditionDisjointCondition A)
    (hAs : ∀ A, PrimeConditionCondition_18 A) : ComputableConditionCondition_11 := by
  intro hZImpl
  choose A hA using hZImpl
  exact ⟨factorialInProof_68 A, arithmeticRoth_94 A hMC hCF hLogBound_47 hPowBound_76 hV (algebraMapInProof_155 A) hIcoMembership_2 (hAlgebraMapMembership A)
    (hAs A) hA⟩

theorem factorialArithmeticRoth (hMC : FactorialCondition_12) (hCF : FactorialCondition_9)
    (hLogBound_47 : FactorialConditionCondition_8) (hPowBound_76 : FactorialCondition_11) (hV : DisjointCondition)
    (algebraMapInProof_155 : ∀ A, ComputableConditionCondition_3 A) (hIcoMembership_2 : ArithmeticRothCondition_39) (hAlgebraMapMembership : ∀ A, FactorialConditionDisjointCondition A)
    (hAs : ∀ A, PrimeConditionCondition_18 A) (hS : ComputablePrimeConditionCondition) (hBC : ComputableCondition_82) :
    ArithmeticRothCondition_38 := by
  rintro ⟨A, hasCompactSupportInProof_5, hA⟩
  exact hS (fun x => factorialInProof_68 A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A hasCompactSupportInProof_5)
    (arithmeticRoth_94 A hMC hCF hLogBound_47 hPowBound_76 hV (algebraMapInProof_155 A) hIcoMembership_2 (hAlgebraMapMembership A) (hAs A) hA)

theorem gamMvPolynomial (hN : NumberFieldFormHeightCondition_6) (hP : NumberFieldFinitePlaceCondition_35) (hU : ComputableConditionCondition_5)
    (hB : ArithmeticRothCondition_46) (hV : DisjointCondition) (hC : CommGroupCondition)
    (hA : DisjointConditionCondition_2) (absoluteValueInProof_13 : ExpConditionCondition_6) (hW : ArithmeticRothCondition_35) :
    ComputableConditionCondition_10 := by
  intro valueInProof_6 K _ _ N k m B A G gam_3
  have hE := arithmeticRoth_98 hN hP hU hB hV hC hA valueInProof_6
  have hsetImpl : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => matrixInProof_348 B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => matrixInProof_348 B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [hsetImpl]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW absoluteValueInProof_13 K N k B A gam_3 (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => matrixInProof_348 B A n x.1 x.2) (G l) = 0}
      = {n | expInProof_30 a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end Arithmetic.Roth.Subspace
