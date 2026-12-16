module
public import P.DiophantineApplications.CurveFunctionFields.Derivation2

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues.MapRatAlgebraMapToIntermediateTheory
open MvPolynomial Arithmetic.V.SchemeSetting

theorem bigDivisorialGt {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : ComputableIrreducibleCondition K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), MvPolynomialPrimeCondition O → P.ChartAsIdealCondition O m (φ i)) :
    BigDivisorial ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have hIsTranscendenceBasisEqBy_3 : IsTranscendenceBasis ℚ t := by
    have := isTranscendenceBasisInProof_16 e.symm (isTranscendenceBasisInProof_14 P)
    convert this using 1
    funext l
    simp [← het l]
  have hIsAlgebraicEqBy_9 : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact hIsTranscendenceBasisEqBy_3.isAlgebraic_field.isAlgebraic z
  let D₁ := derivationInProof_32 e P.D₁
  let D₂ := derivationInProof_32 e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, derivationIdentity_25, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have hConstantCoeffEqZero : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have rEqZero : f 0 ≠ 0 := by simpa [f] using hConstantCoeffEqZero
  have hW : wedgeD ℚ 2 t = wedgeD ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact piTensorProductNeZero (t 0) (t 1) D₁ D₂ hd m (f 0) rEqZero
  · refine algebraicIndependent_12 e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ rEqZero]
  · obtain ⟨-, hNeInProof, z, -, hz⟩ := hO
    have hdivImpl : MvPolynomialPrimeCondition (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun htop' => hNeInProof (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := htop' ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [comapIffValuation_20]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [polynomialIdentity_79, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, hvImpl, c, hc, hφc⟩ := hreg i _ hdivImpl
    rw [ValuationSubring.mem_comap] at hu hvImpl hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, hvImpl]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [wedgeDIdentity_2 (t 0) (t 1) D₁ D₂ hd hIsAlgebraicEqBy_9 (e.symm u) (e.symm v), piTensorProductIdentity, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, ComputableIrreducibleCondition.arithmeticEqMvPolynomial, map_sub, D₁, D₂, derivationIdentity_25, RingEquiv.apply_symm_apply]

end Arithmetic.Deduction.RationalValues.MapRatAlgebraMapToIntermediateTheory
