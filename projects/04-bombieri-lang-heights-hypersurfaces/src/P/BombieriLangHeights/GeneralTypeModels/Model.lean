import P.BombieriLangHeights.GeneralTypeModels.LogLiftCondition
import P.BombieriLangHeights.GeneralTypeModels.FunctionField

noncomputable section

namespace Arithmetic.ProjectiveHeights

open HeightTransfer V.SchemeSetting

section AlgebraMapCondition_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def valuationLtOne_4 (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem asIdealSubsetO (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    asIdealInProof A (valuationLtOne_4 A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have hValuationLeOneIffIdentity_5 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at hValuationLeOneIffIdentity_5
  exact (O.valuation_le_one_iff _).1 hValuationLeOneIffIdentity_5

end AlgebraMapCondition_3

variable {M : ℕ} (X : Site M)

open Classical in
def modelInProof_40 : Model ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  adjoin_x := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem hasTrdegBasis : SearchHeightsCondition := by
  intro hclosedInProof_4 updateInProof_19 logHeightInProof_12 M X hGT
  have hT : HasTrdeg ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine logHeightInProof_12.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, overIndep_2, hω⟩ := hGT
  obtain ⟨J, A, hA, hcov⟩ := hclosedInProof_4 ℚ X.K X.n hT ⟨modelInProof_40 X⟩
  refine ⟨hT, m, ω, overIndep_2, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact isRegularOn (asIdealSubsetO (A j) O fun a => hj a a.2)
    (updateInProof_19 ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end Arithmetic.ProjectiveHeights
