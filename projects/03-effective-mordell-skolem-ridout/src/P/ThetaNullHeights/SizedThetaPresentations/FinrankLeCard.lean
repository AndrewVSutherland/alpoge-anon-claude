module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype
open scoped Nat

variable {g M : ℕ}

private lemma iteratedPreimageSubmodule_2 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    iteratedPreimage B y n = Submodule.span B (Set.range (depInProof_12 y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [iteratedPreimage, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [depInProof_12]⟩
    | succ n ih =>
      rw [iteratedPreimage, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (depInProof_12 y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (depInProof_12 y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (depInProof_12 y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [depInProof_12, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact depMemIteratedPreimage B y β

theorem finrankLeCard_7 {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (iteratedPreimage B y n) ≤ Fintype.card ι ^ n := by
  rw [iteratedPreimageSubmodule_2]
  have h := finrank_range_le_card (R := B) (depInProof_12 y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end Arithmetic.AbelianHeights.SizedThetaPresentations
