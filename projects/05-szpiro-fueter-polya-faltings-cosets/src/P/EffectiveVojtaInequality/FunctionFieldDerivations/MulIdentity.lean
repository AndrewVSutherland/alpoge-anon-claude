module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2

@[expose] public section

noncomputable section

namespace Corollaries.GeneratedCotangent

open MvPolynomial

theorem mulIdentity_749 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {ρ : K}
    (hρ : ¬ IsIntegral A ρ) :
    ∃ (s : ℕ) (T : Fin s → K) (q : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K))
      (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
      IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T ∧ Prime q ∧ 1 < v ρ ∧
      v (aeval T q) < 1 ∧
      (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K),
        ¬ q ∣ b ∧ x * aeval T b = aeval T a) ∧
      (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
      (∀ b ∈ B, v b ≤ 1) ∧ (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) ∧
      ∀ a ∈ A, a ∈ B := by
  classical
  obtain ⟨S, hS⟩ := hA
  set κ : IntermediateField ℚ K := ⊥
  have hASImpl : A ≤ (Algebra.adjoin κ (S : Set K)).restrictScalars ℚ := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hx)
  have htop : IntermediateField.adjoin κ (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨p, hp, r, hr, rfl⟩ := hK x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (hASImpl hp))
      (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (hASImpl hr))
  have hfg : (⊤ : IntermediateField κ K).FG := ⟨S, htop⟩
  let matrixInl_4 : Subalgebra κ K :=
    { carrier := A
      mul_mem' := A.mul_mem
      add_mem' := A.add_mem
      algebraMap_mem' := fun r => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp r.2
        change (r : K) ∈ A
        rw [← hc]
        exact A.algebraMap_mem c }
  have hSubmoduleDepEqBy : matrixInl_4.FG := by
    refine ⟨S, le_antisymm ?_ fun x hx => hASImpl hx⟩
    rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ A
    rw [← hS]
    exact Algebra.subset_adjoin hx
  have hIsIntegralIdentity_39 : ¬ IsIntegral matrixInl_4 ρ := fun h =>
    hρ (Arithmetic.V.DerivationCharZeroTheory.isIntegralInProof_5 (fun x hx => hx) h)
  obtain ⟨s, T, hT, hMulNonneg_2, realInProof_71⟩ := Arithmetic.V.DerivationCharZeroTheory.finiteDimensionalIffFg K κ hfg matrixInl_4 hSubmoduleDepEqBy ρ hIsIntegralIdentity_39
  obtain ⟨q, v, R, B, e, hq, shiftInProof_7, polynomialAeval_26, hR, hB, hBe, integralClosureAdjoin, hunit⟩ :=
    Arithmetic.V.DerivationCharZeroTheory.injectiveAeval K κ hfg s T hT ρ realInProof_71
  refine ⟨s, T, q, v, R, B, e, hT, hq, shiftInProof_7, polynomialAeval_26, hR, hB, hBe, integralClosureAdjoin, hunit, fun a ha => ?_⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    refine (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [map_one, mul_one]
    rfl
  exact (hB a).mpr (Arithmetic.V.DerivationCharZeroTheory.isIntegralInProof_5 hsub (hMulNonneg_2 a ha))

end Corollaries.GeneratedCotangent
