import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.EFromBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open FixedLocusForms

def CutOutInWeightMatrixCondition : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ →
  MatrixRankEvalDistinctSpanData D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeightImpl H₀ y' s₀ → MatrixRankEvalDistinctSpanData H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ CommuteIsHomogeneousCondition ρ₀ a₀ φ₀, b * matrixInProof_8 e₁ = matrixInProof_8 e₁ * b) →
  submonoidInProof_5 ρ₀ matrixInProof_953 a₀ (aevalIff_2 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e X q → SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X → submonoidInProof_4 D X α →
    l * α = α * t i → subringInProof_7 ρ ψ a (matrixInProof_6 α) (e i) e' → DenMatrixCondition X e' → MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) → DenMatrixCondition 1 φ → φ * ι' = α * ι * φ₀ →
    PrimeMatrixCondition H₀ H ι' X X → matrixInProof_7 H ι' s₀ s → KInProof H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : FlipCondition m ℤ) A, 0 < N →
      A = (fun x => aevalIff_2 φ x + aevalIff_2 (α * ι) c₀) '' subgroupRingAut H (matrixInProof_6 l') → ∀ x ∈ A, ∀ x' ∈ A, expSym (d * N) g 1 → (SubgroupZModCondition.isAlgebraicIff g)ᵀ * ψ * SubgroupZModCondition.isAlgebraicIff g = ψ →
      SubgroupZModCondition.isAlgebraicIff g * (1 - e') = 1 - e' → matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g) * (Jy ρ z x * matrixInProof_6 e') = Jy ρ z x' * matrixInProof_6 e' * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g) →
      ∃ γ ∈ D.subMembership N, isAlgebraicIff γ * l = l * isAlgebraicIff γ ∧ arithmeticAction γ '' A = A ∧ arithmeticAction γ x = x' ∧
        ∀ y, aevalIff_2 l y = y → matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g) * (Jy ρ z y * matrixInProof_6 e') = Jy ρ z (arithmeticAction γ y) * matrixInProof_6 e' * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g)

end PureShimura.MulLeftRightNsmulMemTheory
