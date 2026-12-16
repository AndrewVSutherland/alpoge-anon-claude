module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial

namespace MinimalPrimTheory

variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
  [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L]

theorem xMemO_6 (seqInProof : SubalgebraMvPolynomialCondition_2) (hCS : MvPolynomialSubmoduleCondition_5) (G : ℕ → ℕ)
    (P : ℕ → Subalgebra (MvPolynomial τ ℚ) L → Prop) (m₀ δ : ℕ) (e : Fin δ → L) (D : MvPolynomial τ ℚ)
    (valuationSubringRatFunc_4 : Subalgebra (MvPolynomial τ ℚ) L) (hinj : Function.Injective (algebraMap (MvPolynomial τ ℚ) L))
    (he : LinearIndependent (MvPolynomial τ ℚ) e)
    (hSubalgebraEqSubmodule : Subalgebra.toSubmodule valuationSubringRatFunc_4 = Submodule.span (MvPolynomial τ ℚ) (Set.range e)) (hD : D ≠ 0)
    (isIntegralMvPolynomial_8 : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ valuationSubringRatFunc_4) (hdivImpl : MvPolynomialPrimeCondition (Subalgebra.toSubmodule valuationSubringRatFunc_4))
    (hP₀ : P m₀ valuationSubringRatFunc_4)
    (hstepImpl : ∀ k (O O' : Subalgebra (MvPolynomial τ ℚ) L), P (G^[k] m₀) O → valuationSubringRatFunc_4 ≤ O →
      (O' : Set L) = multipliersInProof (arithmeticInProof_64 O D) → P (G^[k + 1] m₀) O') :
    ∃ j ≤ δ * D.totalDegree, ∃ O : Subalgebra (MvPolynomial τ ℚ) L, P (G^[j] m₀) O ∧ valuationSubringRatFunc_4 ≤ O ∧
      (Subalgebra.toSubmodule O).FG ∧ ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O := by
  classical
  let Ok : Subalgebra (MvPolynomial τ ℚ) L → Prop := fun O =>
    (Subalgebra.toSubmodule O).FG ∧ valuationSubringRatFunc_4 ≤ O ∧ MvPolynomialPrimeCondition (Subalgebra.toSubmodule O)
  have hnext : ∀ O, Ok O → ∃ O' : Subalgebra (MvPolynomial τ ℚ) L, (O' : Set L) = multipliersInProof (arithmeticInProof_64 O D) ∧
      O ≤ O' ∧ (Subalgebra.toSubmodule O').FG ∧
      (MvPolynomialPrimeCondition (Subalgebra.toSubmodule O) → MvPolynomialPrimeCondition (Subalgebra.toSubmodule O')) ∧
      (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O) :=
    fun O hO => seqInProof τ L O D hO.1 hD fun x hx => hO.2.1 (isIntegralMvPolynomial_8 x hx)
  let rangeEqD : {O // Ok O} → {O // Ok O} := fun O =>
    ⟨Classical.choose (hnext O.1 O.2), (Classical.choose_spec (hnext O.1 O.2)).2.2.1,
      O.2.2.1.trans (Classical.choose_spec (hnext O.1 O.2)).2.1,
      (Classical.choose_spec (hnext O.1 O.2)).2.2.2.1 O.2.2.2⟩
  have hSubalgebraEqBy_16 : (Subalgebra.toSubmodule valuationSubringRatFunc_4).FG := by
    rw [hSubalgebraEqSubmodule]; exact Submodule.fg_span (Set.finite_range e)
  let seq : ℕ → {O // Ok O} := fun k => rangeEqD^[k] ⟨valuationSubringRatFunc_4, hSubalgebraEqBy_16, le_rfl, hdivImpl⟩
  have hseq : ∀ k, seq (k + 1) = rangeEqD (seq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun k => Subalgebra.toSubmodule (seq k).1 := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hseq k]
    exact (Classical.choose_spec (hnext (seq k).1 (seq k).2)).2.1
  have hP : ∀ k, P (G^[k] m₀) (seq k).1 := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [hseq k]
      exact hstepImpl k _ _ ih (seq k).2.2.1 (Classical.choose_spec (hnext (seq k).1 (seq k).2)).1
  obtain ⟨j, hj, hle⟩ := hCS τ L δ e D (fun k => Subalgebra.toSubmodule (seq k).1) hinj he hD hmono
    (fun i => by
      show e i ∈ Subalgebra.toSubmodule (seq 0).1
      exact hSubalgebraEqSubmodule ▸ Submodule.subset_span (Set.mem_range_self i))
    (fun k => (seq k).2.2.2)
    (fun k x hx => by
      have hint : IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg _ (seq k).2.1 x hx
      rw [← hSubalgebraEqSubmodule]; exact isIntegralMvPolynomial_8 x hint)
  refine ⟨j, hj, (seq j).1, hP j, (seq j).2.2.1, (seq j).2.1, ?_⟩
  have h := (Classical.choose_spec (hnext (seq j).1 (seq j).2)).2.2.2.2
  rw [hseq j] at hle
  exact h hle

end MinimalPrimTheory
end Arithmetic.EffectiveAlgebra
