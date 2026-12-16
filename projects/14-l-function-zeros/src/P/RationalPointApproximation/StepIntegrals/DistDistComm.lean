module

public import P.RationalPointApproximation.StepIntegrals.RelationGt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.MetricSpaceStepConditionConcaveOn.HnNTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]


variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X)

theorem monotoneRelationGt (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.relationGt IntegralIdentityLogCondition n k ⊆ S.relationGt IntegralIdentityLogCondition n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem relationGtInclusion_2 (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.relationGt IntegralIdentityLogCondition n j) (i : ℕ) :
    S.relationGt IntegralIdentityLogCondition m i ⊆ S.relationGt IntegralIdentityLogCondition n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem hnInlMem {IntegralIdentityLogCondition : Set (L2Filtration 𝔏)} {Λ μ : X} (hμ : μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2) :
    μ = Λ ∨ (∃ z ∈ IntegralIdentityLogCondition, μ = S.R Λ z) ∨ ∃ z ∈ IntegralIdentityLogCondition, ∃ w ∈ IntegralIdentityLogCondition, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem distDistComm {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : L2Filtration 𝔏} (hy : CardFilterCondition y) :
    |S.b y m - S.b y m'| ≤ radius y * dist m m' := by
  have h0 : CardFilterCondition (0 : L2Filtration 𝔏) := L2Filtration.valueEqZero_6
  have h := S.subLeDist_3 m hm m' hm' y 0 hy h0
  rw [S.boundedDegreeMvPolynomial_7 m hm, S.boundedDegreeMvPolynomial_7 m' hm', sub_zero, sub_zero] at h
  exact h

end ArtinLSeries.PlaceApproximation.MetricSpaceStepConditionConcaveOn.HnNTheory

